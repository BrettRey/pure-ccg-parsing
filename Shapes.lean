import Std

/-!
This file checks the bracketing lemma for the queue construction, including the
final atomic marker and the degree bound for a left-associated derivation. The
rule evaluator includes arbitrary directional suffixes and optional substitution.
The SAT and Clique reductions are proved in the paper.
-/

namespace PureCCG

inductive Atom where
  | control | marker | cell
  deriving DecidableEq

structure Name where
  sort : Atom
  index : Nat
  deriving DecidableEq

inductive Dir where
  | fwd | bwd
  deriving DecidableEq

inductive Cat where
  | atom (a : Name)
  | slash (left : Cat) (dir : Dir) (right : Cat)
  deriving DecidableEq

abbrev Arg := Dir × Cat

/-- A category written as its atomic target and left spine, innermost argument first. -/
structure Spine where
  head : Name
  args : List Arg
  deriving DecidableEq

def flatten : Cat → Spine
  | .atom a => ⟨a, []⟩
  | .slash x d y => let s := flatten x; ⟨s.head, s.args ++ [(d,y)]⟩

/-- Strip precisely the concrete prefix from the secondary category's argument list. -/
def strip : List Arg → List Arg → Option (List Arg)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, q :: qs => if p = q then strip ps qs else none

/-- One oriented rule, with either zero or one shared arguments. The excess may have
any length and arbitrary slash directions. A finite degree cap only removes steps. -/
def step (d : Dir) (substitution : Bool) (primary secondary : Spine) : Option Spine := do
  let (shared, rest) ← if substitution then
    match primary.args.reverse with
    | a :: t => some ([a], t)
    | [] => none
  else some ([], primary.args.reverse)
  let (dir,y) :: xs := rest | none
  if dir != d then none else
    let bridge := flatten y
    if secondary.head != bridge.head then none else
      let β ← strip (bridge.args ++ shared) secondary.args
      return ⟨primary.head, xs.reverse ++ shared ++ β⟩

def headName (a : Atom) (i : Nat) : Name := ⟨a,i⟩
def atom (a : Atom) (i : Nat) := Cat.atom (headName a i)
def tag (i : Nat) : Arg := (.fwd, atom .marker i)
def val (i : Nat) : Arg := (.fwd, atom .cell i)

def packet (a : Name) (v : List Nat) (t : Nat) : Spine :=
  ⟨a, v.map val ++ [tag t]⟩

def readOp (h h' b : Nat) : Spine :=
  ⟨headName .control h', [(.bwd, .slash (atom .control h) .fwd (atom .cell b))]⟩

def writeOp (s : Nat) (v : List Nat) (t : Nat) : Spine := packet (headName .marker s) v t

theorem forward_write (h : Name) (q v : List Nat) (t s t' : Nat) :
    step .fwd false (packet h q t) (packet (headName .marker s) v t') =
      (if s = t then some (packet h (q ++ v) t') else none) := by
  simp [step, packet, flatten, tag, atom, headName, strip, List.append_assoc]

theorem backward_read (h h' k : Nat) (q : List Nat) (t b : Nat) :
    step .bwd false (readOp h h' b) (packet (headName .control k) q t) =
      (match q with
       | [] => none
       | x :: xs => if k = h ∧ x = b then some (packet (headName .control h') xs t) else none) := by
  cases q <;> simp [step, packet, readOp, flatten, tag, val, atom, headName, strip]
  all_goals grind

theorem packet_as_backward (h : Name) (q : List Nat) (t : Nat) (r : Spine) (sub : Bool) :
    step .bwd sub (packet h q t) r = none := by
  cases sub <;> simp [step, packet, tag, atom, headName]
  rw [← List.map_reverse]
  cases q.reverse <;> rfl


/-- Forward substitution would require a secondary whose target is a cell. -/
theorem no_substitution (h : Name) (q : List Nat) (t : Nat) (r : Spine)
    (hr : r.head.sort ≠ .cell) : step .fwd true (packet h q t) r = none := by
  simp [step, packet, tag, ← List.map_reverse]
  cases q.reverse with
  | nil => rfl
  | cons x xs =>
    have hx : r.head ≠ headName .cell x := fun e => hr (congrArg Name.sort e)
    simp [val, flatten, atom, hx]

theorem read_as_forward (h k b : Nat) (r : Spine) (sub : Bool) :
    step .fwd sub (readOp h k b) r = none := by
  cases sub <;> rfl

theorem read_substitute (h k b : Nat) (r : Spine) :
    step .bwd true (readOp h k b) r = none := rfl

theorem forward_packet_read (p : Name) (q : List Nat) (t h k b : Nat) :
    step .fwd false (packet p q t) (readOp h k b) = none := by
  simp [step, packet, readOp, tag, atom, flatten, headName]

theorem backward_read_write (h k b s t : Nat) (v : List Nat) :
    step .bwd false (readOp h k b) (packet (headName .marker s) v t) = none := by
  simp [step, readOp, packet, flatten, atom, headName]

theorem backward_read_read (h k b h' k' b' : Nat) :
    step .bwd false (readOp h k b) (readOp h' k' b') = none := by
  simp [step, readOp, flatten, atom, headName, strip]

/-- Surface order is left to right, with the primary on the right for backward rules. -/
def Combines (l r o : Spine) : Prop :=
  ∃ sub : Bool, step .fwd sub l r = some o ∨ step .bwd sub r l = some o

inductive Shape where
  | core (h : Nat) (q : List Nat) (t : Nat)
  | write (s : Nat) (v : List Nat) (t : Nat)
  | read (h h' b : Nat)

def Shape.repr : Shape → Spine
  | .core h q t => packet (headName .control h) q t
  | .write s v t => writeOp s v t
  | .read h h' b => readOp h h' b

/-- A right subtree containing the leftmost seed is excluded by surface order. -/
inductive Op where
  | write (s : Nat) (v : List Nat) (t : Nat)
  | read (h h' b : Nat)

def Op.shape : Op → Shape
  | .write s v t => .write s v t
  | .read h h' b => .read h h' b

/-- The queue protocol in surface word order. This definition has no CCG rules. -/
def applyOp : Shape → Op → Option Shape
  | .core h q s, .write a v t =>
    if a = s then some (.core h (q ++ v) t) else none
  | .write i u s, .write a v t =>
    if a = s then some (.write i (u ++ v) t) else none
  | .core k (x :: xs) t, .read h h' b =>
    if k = h ∧ x = b then some (.core h' xs t) else none
  | _, _ => none

theorem head_safe (r : Shape) : r.repr.head.sort ≠ .cell := by cases r <;> simp [Shape.repr, packet, writeOp, readOp, headName]

/-- Complete inversion of one genuine rule instance when the right input is an
operation. Composition may copy an arbitrary suffix in either direction. -/
theorem local_sound {o : Spine} (l : Shape) (r : Op)
    (rule : Combines l.repr r.shape.repr o) :
    (applyOp l r).map Shape.repr = some o := by
  obtain ⟨sub, rule⟩ := rule
  have hL := head_safe l
  have hR := head_safe r.shape
  cases l <;> cases r <;> cases sub <;>
    simp only [Shape.repr, Op.shape, writeOp] at * <;>
    simp_all only [forward_write, backward_read, packet_as_backward,
      read_as_forward, read_substitute, forward_packet_read, backward_read_write,
      backward_read_read, reduceCtorEq, false_or, or_false]
  all_goals first
    | rw [no_substitution _ _ _ _ hR] at rule; contradiction
    | contradiction
    | split at rule <;> simp_all [applyOp, Shape.repr, writeOp]
    | rename_i q t h h' b; cases q <;> simp_all [applyOp, Shape.repr]


/-- Extend a spine by any suffix, retaining all slash directions and categories. -/
def extend (x : Spine) (u : List Arg) : Spine := ⟨x.head, x.args ++ u⟩

theorem strip_append (a b : List Arg) : strip a (a ++ b) = some b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simpa [strip] using ih

/-- Every forward or backward composition instance is covered by the evaluator. -/
theorem composition_scheme (x : Spine) (y : Cat) (β : List Arg) (d : Dir) :
    step d false (extend x [(d,y)]) (extend (flatten y) β) = some (extend x β) := by
  simp [step, extend, strip_append]

/-- Every forward or backward substitution instance with one shared argument is covered. -/
theorem substitution_scheme (x : Spine) (y : Cat) (a : Arg) (β : List Arg) (d : Dir) :
    step d true (extend x [(d,y),a]) (extend (flatten y) (a :: β)) =
      some (extend x (a :: β)) := by
  have hs := strip_append ((flatten y).args ++ [a]) β
  simp only [List.append_assoc, List.singleton_append] at hs
  simp [step, extend, hs, List.append_assoc]

def run (s : Shape) : List Op → Option Shape
  | [] => some s
  | a :: rest => (applyOp s a).bind (fun t => run t rest)

theorem run_append (l r : List Op) (s : Shape) :
    run s (l ++ r) = (run s l).bind (fun t => run t r) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [run, ih, Option.bind_assoc]

theorem write_assoc (s : Shape) (i j k : Nat) (v u : List Nat) :
    ((applyOp s (.write i v j)).bind (fun s' => applyOp s' (.write j u k))) =
      applyOp s (.write i (v ++ u) k) := by
  cases s <;> simp [applyOp]
  all_goals split <;> simp_all [List.append_assoc]

/-- Every bracketing of an interval of operation tokens. -/
inductive Tree : List Op → Spine → Prop
  | leaf (a : Op) : Tree [a] a.shape.repr
  | join {u v l r o} : Tree u l → Tree v r → Combines l r o → Tree (u ++ v) o

theorem merge_ops (a b : Op) {o : Spine} (h : Combines a.shape.repr b.shape.repr o) :
    ∃ c : Op, c.shape.repr = o ∧
      ∀ s, ((applyOp s a).bind (fun s' => applyOp s' b)) = applyOp s c := by
  have inv := local_sound a.shape b h
  cases a <;> cases b <;> simp [applyOp, Op.shape] at inv
  obtain ⟨rfl, rfl⟩ := inv
  exact ⟨_, rfl, fun s => write_assoc s _ _ _ _ _⟩

/-- Every successful operation subtree acts exactly like one operation on every
starting packet. Therefore coalescing writes inside a tree cannot reorder them. -/
theorem op_tree_sound {ops o} (tree : Tree ops o) :
    ∃ c : Op, c.shape.repr = o ∧ ∀ s, run s ops = applyOp s c := by
  induction tree with
  | leaf a => exact ⟨a, rfl, fun s => by simp [run]⟩
  | join left right rule ihL ihR =>
    obtain ⟨a, rfl, ha⟩ := ihL
    obtain ⟨b, rfl, hb⟩ := ihR
    obtain ⟨c, hc, hab⟩ := merge_ops a b rule
    exact ⟨c, hc, fun s => by simp only [run_append, ha, hb, hab]⟩

/-- Every binary bracketing with the seed token at the left edge. -/
inductive Prefix (seed : Shape) : List Op → Spine → Prop
  | start : Prefix seed [] seed.repr
  | join {u v l r o} : Prefix seed u l → Tree v r → Combines l r o → Prefix seed (u ++ v) o

theorem prefix_sound {seed ops o} (p : Prefix seed ops o) :
    ∃ s, run seed ops = some s ∧ s.repr = o := by
  induction p with
  | start => exact ⟨_, rfl, rfl⟩
  | join left right rule ih =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨r, rfl, hr⟩ := op_tree_sound right
    obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp (local_sound s r rule)
    exact ⟨t, by simp only [run_append, hs, Option.bind_some, hr, ht], he⟩

/-- A suffix with no outstanding marker argument, formed by absorbing the final marker. -/
def markerSuffix (p : Nat) (q : List Nat) : Spine := ⟨headName .marker p, q.map val⟩

def drained (h : Nat) (q : List Nat) : Spine := ⟨headName .control h, q.map val⟩

theorem forward_close (a : Name) (q u : List Nat) (t p : Nat) :
    step .fwd false (packet a q t) (markerSuffix p u) =
      if p = t then some ⟨a, (q ++ u).map val⟩ else none := by
  simp [step, packet, markerSuffix, flatten, tag, atom, headName, strip]

theorem suffix_as_backward (p : Nat) (u : List Nat) (r : Spine) (sub : Bool) :
    step .bwd sub (markerSuffix p u) r = none := by
  cases sub <;> simp only [step, markerSuffix, ← List.map_reverse]
  all_goals cases u.reverse with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

/-- At a join with a suffix ending in the final marker, only ordinary forward
composition (including application) can fire. -/
theorem combine_suffix {l o : Spine} {p : Nat} {u : List Nat}
    (hl : (∃ h q t, l = packet h q t) ∨ (∃ h k b, l = readOp h k b))
    (join : Combines l (markerSuffix p u) o) :
    step .fwd false l (markerSuffix p u) = some o := by
  obtain ⟨sub, hf | hb⟩ := join
  · cases sub
    · exact hf
    · rcases hl with ⟨h, q, t, rfl⟩ | ⟨h, k, b, rfl⟩
      · rw [no_substitution _ _ _ _ (by simp [markerSuffix, headName])] at hf
        contradiction
      · rw [read_as_forward] at hf
        contradiction
  · rw [suffix_as_backward] at hb
    contradiction

/-- An arbitrary bracketing of operations followed by the final marker. -/
inductive Suffix (endMarker : Nat) : List Op → Spine → Prop
  | stop : Suffix endMarker [] (markerSuffix endMarker [])
  | join {u v l r o} : Tree u l → Suffix endMarker v r → Combines l r o →
      Suffix endMarker (u ++ v) o

theorem run_write_no_read {ops s v t out} (ok : run (.write s v t) ops = some out) :
    ∀ h k b, Op.read h k b ∉ ops := by
  induction ops generalizing s v t with
  | nil => simp
  | cons a ops ih =>
    cases a with
    | read => simp [run, applyOp] at ok
    | write i w j =>
      by_cases matchMarker : i = t
      · simp [run, applyOp, matchMarker] at ok
        simpa using ih ok
      · simp [run, applyOp, matchMarker] at ok

/-- A derivable suffix consists only of writes followed by the final marker. -/
theorem suffix_sound {endMarker ops o} (s : Suffix endMarker ops o) :
    (∀ h k b, Op.read h k b ∉ ops) ∧ ∃ p u, o = markerSuffix p u := by
  induction s with
  | stop => exact ⟨by simp, ⟨_, [], rfl⟩⟩
  | join left right rule ih =>
    obtain ⟨hr, p, u, rfl⟩ := ih
    obtain ⟨a, rfl, effect⟩ := op_tree_sound left
    cases a with
    | read h k b =>
      have forward := combine_suffix (Or.inr ⟨h, k, b, rfl⟩) rule
      rw [read_as_forward] at forward
      contradiction
    | write a v t =>
      have forward := combine_suffix (Or.inl ⟨headName .marker a, v, t, rfl⟩) rule
      change step .fwd false (packet (headName .marker a) v t) (markerSuffix p u) = _ at forward
      rw [forward_close] at forward
      split at forward
      · refine ⟨?_, ⟨a, v ++ u, by simpa [markerSuffix] using (Option.some.inj forward).symm⟩⟩
        intro h k b member
        rcases List.mem_append.mp member with inLeft | inRight
        · have ok := effect (.write a [] a)
          simp [applyOp] at ok
          exact run_write_no_read ok h k b inLeft
        · exact hr h k b inRight
      · contradiction

/-- At the root, the two children contain the first and final tokens respectively. -/
inductive Complete (seed : Shape) (endMarker : Nat) : List Op → Spine → Prop
  | join {u v l r o} : Prefix seed u l → Suffix endMarker v r → Combines l r o →
      Complete seed endMarker (u ++ v) o

theorem tree_nonempty {ops o} (tree : Tree ops o) : ops ≠ [] := by
  induction tree with
  | leaf => simp
  | join _ _ _ left _ => simp [left]

theorem suffix_empty {p ops o} (s : Suffix p ops o) (empty : ops = []) :
    o = markerSuffix p [] := by
  cases s with
  | stop => rfl
  | join left _ _ => exact (tree_nonempty left (List.append_eq_nil_iff.mp empty).1).elim

theorem run_core {ops h q t out} (ok : run (.core h q t) ops = some out) :
    ∃ h' q' t', out = .core h' q' t' := by
  induction ops generalizing h q t with
  | nil => exact ⟨h, q, t, (Option.some.inj ok).symm⟩
  | cons a ops ih =>
    cases a with
    | write i v j =>
      by_cases marker : i = t
      · exact ih (by simpa [run, applyOp, marker] using ok)
      · simp [run, applyOp, marker] at ok
    | read k k' b =>
      cases q with
      | nil => simp [run, applyOp] at ok
      | cons x xs =>
        by_cases matched : h = k ∧ x = b
        · exact ih (by simpa [run, applyOp, matched] using ok)
        · simp [run, applyOp, matched] at ok

theorem root_sound {h q t p ops o} (derivation : Complete (.core h q t) p ops o)
    {k k' b} (penultimate : ops.getLast? = some (.read k k' b)) :
    ∃ h' q', run (.core h q t) ops = some (.core h' q' p) ∧ o = drained h' q' := by
  cases derivation with
  | @join u v l r o pre suffix rule =>
    have noneRead := (suffix_sound suffix).1
    have empty : v = [] := by
      cases last : v.getLast? with
      | none => exact List.getLast?_eq_none_iff.mp last
      | some a =>
        have eqRead : a = .read k k' b := by
          simpa [List.getLast?_append, last] using penultimate
        subst a
        obtain ⟨vs, rfl⟩ := List.getLast?_eq_some_iff.mp last
        exact (noneRead k k' b (by simp)).elim
    subst v
    have endCat := suffix_empty suffix rfl
    subst r
    obtain ⟨out, ran, rfl⟩ := prefix_sound pre
    obtain ⟨h', q', t', rfl⟩ := run_core ran
    have close := combine_suffix (Or.inl ⟨headName .control h', q', t', rfl⟩) rule
    change step .fwd false (packet (headName .control h') q' t') (markerSuffix p []) = _ at close
    rw [forward_close] at close
    split at close
    · rename_i matched
      subst t'
      exact ⟨h', q', by simpa using ran, by simpa [drained] using (Option.some.inj close).symm⟩
    · contradiction

/-- Forward implication of Lemma 1. The unrestricted rule evaluator admits
every degree and both choices of rule family, so this also covers capped inventories. -/
theorem bracketing_sound {h t p s ops} (accepted : Complete (.core h [] t) p ops (drained s []))
    {k k' b} (penultimate : ops.getLast? = some (.read k k' b)) :
    run (.core h [] t) ops = some (.core s [] p) := by
  obtain ⟨h', q', ran, final⟩ := root_sound accepted penultimate
  have state := congrArg (fun c : Spine => c.head.index) final
  have queue := congrArg (fun c : Spine => c.args.length) final
  simp [drained, headName] at state queue
  have empty : q' = [] := List.length_eq_zero_iff.mp queue.symm
  subst h'
  subst q'
  exact ran

/-- The paper's composition schema with a bound on the copied suffix. -/
inductive CappedComposition (cap : Nat) (d : Dir) : Spine → Spine → Spine → Prop
  | use (x : Spine) (y : Cat) (β : List Arg) (within : β.length ≤ cap) :
      CappedComposition cap d (extend x [(d, y)]) (extend (flatten y) β) (extend x β)

def CappedJoin (cap : Nat) (l r o : Spine) : Prop :=
  CappedComposition cap .fwd l r o ∨ CappedComposition cap .bwd r l o

/-- The degree of a queue operation when it is defined on a queue. -/
def operationDegree (queue : Shape) : Op → Nat
  | .write _ v _ => v.length + 1
  | .read .. => match queue with
    | .core _ q _ => q.length
    | _ => 0

/-- String-order execution subject to the rule degree cap. -/
inductive BoundedRun (cap : Nat) : Shape → List Op → Shape → Prop
  | stop (s : Shape) : BoundedRun cap s [] s
  | next {s t out a ops} : applyOp s a = some t → operationDegree s a ≤ cap →
      BoundedRun cap t ops out → BoundedRun cap s (a :: ops) out

theorem capped_operation {cap h q t a out} (exec : applyOp (.core h q t) a = some out)
    (within : operationDegree (.core h q t) a ≤ cap) :
    (∃ h' q' t', out = .core h' q' t') ∧
      CappedJoin cap (packet (headName .control h) q t) a.shape.repr out.repr := by
  cases a with
  | write i v j =>
    by_cases marker : i = t
    · subst i
      simp [applyOp] at exec
      subst out
      refine ⟨⟨_, _, _, rfl⟩, Or.inl ?_⟩
      have rule := CappedComposition.use (cap := cap) (d := .fwd)
        (drained h q) (atom .marker t) (v.map val ++ [tag j])
        (by simpa [operationDegree] using within)
      simpa [Shape.repr, Op.shape, writeOp, packet, drained, flatten, extend, tag, atom,
        List.map_append, List.append_assoc] using rule
    · simp [applyOp, marker] at exec
  | read k k' b =>
    cases q with
    | nil => simp [applyOp] at exec
    | cons x xs =>
      by_cases matched : h = k ∧ x = b
      · obtain ⟨rfl, rfl⟩ := matched
        simp [applyOp] at exec
        subst out
        refine ⟨⟨_, _, _, rfl⟩, Or.inr ?_⟩
        have rule := CappedComposition.use (cap := cap) (d := .bwd)
          (drained k' []) (.slash (atom .control h) .fwd (atom .cell x))
          (xs.map val ++ [tag t])
          (by simpa [operationDegree, Nat.add_comm] using within)
        simpa [Shape.repr, Op.shape, packet, readOp, drained, flatten, extend, val, atom]
          using rule
      · simp [applyOp, matched] at exec

/-- The left branch adds one lexical operation at each join. -/
inductive LeftAssociated (cap : Nat) (seed : Shape) : List Op → Spine → Prop
  | start : LeftAssociated cap seed [] seed.repr
  | next {ops l o} (a : Op) : LeftAssociated cap seed ops l →
      CappedJoin cap l a.shape.repr o → LeftAssociated cap seed (ops ++ [a]) o

theorem bounded_run_left_associated {cap current ops out}
    (runOps : BoundedRun cap current ops out) {h q t}
    (core : current = .core h q t) {seed done}
    (pre : LeftAssociated cap seed done current.repr) :
    LeftAssociated cap seed (done ++ ops) out.repr := by
  induction runOps generalizing h q t done with
  | stop => simpa using pre
  | @next current next out a ops step within _ ih =>
    subst current
    obtain ⟨⟨h', q', t', shape⟩, rule⟩ := capped_operation step within
    have nextPrefix := LeftAssociated.next a pre rule
    simpa [List.append_assoc] using ih shape nextPrefix

/-- Converse of Lemma 1. The final join is application, of degree zero. -/
theorem bracketing_complete {cap h t p s ops}
    (execution : BoundedRun cap (.core h [] t) ops (.core s [] p)) :
    LeftAssociated cap (.core h [] t) ops (packet (headName .control s) [] p) ∧
      CappedComposition cap .fwd (packet (headName .control s) [] p)
        (markerSuffix p []) (drained s []) := by
  constructor
  · simpa [Shape.repr] using bounded_run_left_associated execution rfl LeftAssociated.start
  · exact CappedComposition.use (drained s []) (atom .marker p) [] (Nat.zero_le cap)

end PureCCG
