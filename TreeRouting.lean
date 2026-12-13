import TreeWitness

/-! Group the coordinates of any local independent-source implementation
into the four inputs of Gate.Scheme. Redundant copies of seed coordinates
are ignored. The random splice lemma certifies the exact output law. -/
noncomputable section
open scoped Classical
open GeoEntropy.Roof GeoEntropy.Nested
namespace GeoEntropy.Tree.Gate

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {D : E → Type} [∀ e, Fintype (D e)]
  {s : Finset V} {i j : V} {S : E → Finset V} {f : (∀ e, D e) → Bits}

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)] in
theorem whole {T : Finset V} {v : V} (h : s.erase v ⊆ T) (hv : v ∈ T) :
    s ⊆ T := by
  intro x hx
  by_cases ne : x = v
  · exact ne.symm ▸ hv
  exact h (Finset.mem_erase.mpr ⟨ne,hx⟩)

def gate (x : Bits) := x.1 && x.2

omit [∀ e, Fintype (D e)] in
theorem common (ne : i ≠ j) (h : Local (observe s i j) S f) (x y : ∀ e, D e)
    (agree : ∀ e, (s.erase i ⊆ S e ∨ s.erase j ⊆ S e) → x e = y e) :
    gate (f x) = gate (f y) := by
  let small := Finset.univ.filter (fun e => ¬ (s.erase i ⊆ S e ∨ s.erase j ⊆ S e))
  suffices change : ∀ t : Finset E, t ⊆ small → ∀ z : ∀ e, D e,
      (∀ e ∉ t, z e = y e) → gate (f z) = gate (f y) by
    apply change small (Finset.Subset.refl _) x
    intro e he
    exact agree e (by simpa only [small,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using he)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ z hz
    rw [show z = y from funext (fun e => hz e (by simp))]
  | @insert e t he ih =>
    intro sub z hz
    let w := Function.update z e (y e)
    have eq (v : V) (hv : v ∉ S e) :
        observe s i j (f z) v = observe s i j (f w) v := by
      apply h
      intro k hk
      have kn : k ≠ e := by rintro rfl; exact hv hk
      simp [w,kn]
    have missing := (Finset.mem_filter.mp (sub (Finset.mem_insert_self e t))).2
    have step : gate (f z) = gate (f w) := by
      by_cases found : ∃ k ∈ s, k ≠ i ∧ k ≠ j ∧ k ∉ S e
      · obtain ⟨k,hk,ki,kj,kout⟩ := found
        simpa [observe,hk,ki,kj,gate] using eq k kout
      have core (k : V) (hk : k ∈ s) (ki : k ≠ i) (kj : k ≠ j) : k ∈ S e := by
        by_contra no
        exact found ⟨k,hk,ki,kj,no⟩
      have hi : i ∉ S e := by
        intro yes
        apply missing
        right
        intro k hk
        obtain ⟨kj,ks⟩ := Finset.mem_erase.mp hk
        by_cases ki : k = i
        · exact ki.symm ▸ yes
        exact core _ ks ki kj
      have hj : j ∉ S e := by
        intro yes
        apply missing
        left
        intro k hk
        obtain ⟨ki,ks⟩ := Finset.mem_erase.mp hk
        by_cases kj : k = j
        · exact kj.symm ▸ yes
        exact core _ ks ki kj
      have ei : (f z).1 = (f w).1 := by simpa [observe] using eq i hi
      have ej : (f z).2 = (f w).2 := by simpa [observe,ne.symm] using eq j hj
      exact congrArg gate (Prod.ext ei ej)
    refine step.trans (ih (fun k hk => sub (Finset.mem_insert_of_mem hk)) w ?_)
    intro k hk
    by_cases a : k = e
    · subst k
      simp [w]
    simpa [w,a] using hz k (by simp [a,hk])

def pack (s : Finset V) (i j : V) (S : E → Finset V)
    (u t r g : ∀ e, D e) :=
  mixSeed (fun e => s ⊆ S e) u (mixSeed (fun e => s.erase i ⊆ S e) t
    (mixSeed (fun e => s.erase j ⊆ S e) r g))

section Routing
variable (ne : i ≠ j) (h : Local (observe s i j) S f)
include ne h

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)] in
theorem decode (u t r g : ∀ e, D e) :
    ((f (pack s i j S u u r g)).1,(f (pack s i j S u t u g)).2) =
      f (pack s i j S u t r g) := by
  apply Prod.ext
  · have eq := h i (pack s i j S u u r g) (pack s i j S u t r g) (by
      intro e he
      by_cases a : s.erase i ⊆ S e
      · simp only [pack,mixSeed,if_pos (whole a he)]
      simp only [pack,mixSeed,if_neg a])
    simpa [observe] using eq
  · have eq := h j (pack s i j S u t u g) (pack s i j S u t r g) (by
      intro e he
      by_cases a : s.erase j ⊆ S e
      · simp only [pack,mixSeed,if_pos (whole a he)]
      simp only [pack,mixSeed,if_neg a])
    simpa [observe,ne.symm] using eq

variable (q : ∀ e, GeoMI.Law (D e))
def routedBranch (u : ∀ e, D e) (ne : i ≠ j) (h : Local (observe s i j) S f) : Branch where
  I := ∀ e, D e
  J := ∀ e, D e
  K := ∀ e, D e
  r := Roof.dist (seeds q)
  t := Roof.dist (seeds q)
  g := Roof.dist (seeds q)
  b r g := (f (pack s i j S u u r g)).1
  c t g := (f (pack s i j S u t u g)).2
  fixed r t g k := by
    change gate ((f (pack s i j S u u r g)).1,(f (pack s i j S u t u g)).2) =
      gate ((f (pack s i j S u u r k)).1,(f (pack s i j S u t u k)).2)
    rw [decode ne h,decode ne h]
    apply common ne h
    intro e he
    rcases he with hit|hit <;> simp only [pack,mixSeed,if_pos hit]

def routed (ne : i ≠ j) (h : Local (observe s i j) S f) : Scheme where
  U := ∀ e, D e
  weights := Roof.dist (seeds q)
  part u := routedBranch q u ne h
end Routing

theorem splice_avg (q : ∀ e, GeoMI.Law (D e)) (u : E → Prop) (g : (∀ e, D e) → ℝ) :
    let d := Roof.dist (seeds q)
    avg d (fun x => avg d (fun y => g (mixSeed u x y))) = avg d g := by
  let d := Roof.dist (seeds q)
  let W := ∀ e, D e
  let F := fun z : W × W => d.q z.1 * d.q z.2 * g z.1
  let G := fun z : W × W => d.q z.1 * d.q z.2 * g (mixSeed u z.1 z.2)
  have sameSum : ∑ z, G z = ∑ z, F z := by
    refine Fintype.sum_equiv (shuffle u) G F ?_
    rintro ⟨x,y⟩
    dsimp only [G,F,shuffle,Equiv.coe_fn_mk]
    apply congrArg (fun c => c * g (mixSeed u x y))
    dsimp [d,Roof.dist,seeds]
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases h : u e <;> simp [mixSeed,h,mul_comm]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at sameSum
  refine Eq.trans ?_ (sameSum.trans ?_)
  · unfold avg
    dsimp [G,d]
    simp only [Finset.mul_sum,mul_assoc]
    rfl
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [F]
  rw [← Finset.sum_mul,← Finset.mul_sum,d.total,mul_one]

theorem joint (ne : i ≠ j) (h : Local (observe s i j) S f)
    (q : ∀ e, GeoMI.Law (D e)) :
    (routed q ne h).output = imageLaw (Roof.dist (seeds q)) f := by
  let d := Roof.dist (seeds q)
  let W := ∀ e, D e
  apply extLaw
  intro z
  let test := fun x => if f x = z then (1:ℝ) else 0
  have packAvg : avg d (fun u => avg d (fun t => avg d (fun r =>
      avg d (fun g => test (pack s i j S u t r g))))) = avg d test := by
    have inner (u t : W) :
        avg d (fun r => avg d (fun g => test (pack s i j S u t r g))) =
          avg d (fun y => test (mixSeed (fun e => s ⊆ S e) u
            (mixSeed (fun e => s.erase i ⊆ S e) t y))) :=
      splice_avg q (fun e => s.erase j ⊆ S e)
        (fun y => test (mixSeed (fun e => s ⊆ S e) u (mixSeed (fun e => s.erase i ⊆ S e) t y)))
    have mid (u : W) :
        avg d (fun t => avg d (fun r => avg d (fun g => test (pack s i j S u t r g)))) =
          avg d (fun y => test (mixSeed (fun e => s ⊆ S e) u y)) := by
      simp_rw [inner]
      exact splice_avg q _ (fun y => test (mixSeed (fun e => s ⊆ S e) u y))
    simp_rw [mid]
    exact splice_avg q _ test
  dsimp only [Scheme.output,Branch.law,Branch.row,Branch.cell,blend,imageLaw,routed,routedBranch]
  simp_rw [decode ne h]
  simp only [avg,test,mul_ite,mul_one,mul_zero,d] at packAvg
  apply packAvg.trans
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases e : f x = z <;> simp [e]

theorem raw_gap (w : GeoMI.Law Bool) {p : Price V} (f0 : Fork p s i j)
    (hi : p.len {i} = 0) {a b : ℝ} (ea : p.len (s.erase j) = a) (eb : p.len (s.erase i) = b)
    (ha : 0 < a) (hab : a ≤ b) (rare : 2*p.len s ≤ (p.len s-b)*surpr (asDist w) false)
    (l : List Stage) (ord : Ordered l)
    (ca : width l - bonus a l = a) (cb : width l - bonus b l = b)
    (q : ∀ e, GeoMI.Law (D e)) (h : Local (observe s i j) S f)
    (out : imageLaw (Roof.dist (seeds q)) f = target w) :
    price p (observe s i j) l (target w) + a*w.q false*H (asDist w) ≤
      (routed q f0.ne h).cost a b (p.len s) :=
  gap w f0 hi ea eb ha hab rare l ord ca cb _ ((joint f0.ne h q).trans out)

#print axioms common
#print axioms decode
#print axioms splice_avg
#print axioms joint
#print axioms raw_gap
end GeoEntropy.Tree.Gate
