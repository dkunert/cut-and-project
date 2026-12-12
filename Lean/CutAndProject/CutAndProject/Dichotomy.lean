import CutAndProject.Euclidean
import CutAndProject.Irrational

/-!
# The period dichotomy

Section 8 of the paper works with a real slope `a > 0`: the line `y = a x`, the
strip `a (x − ω) ≤ y ≤ a x + ω` and the projection `p̃ (x, y) = x + a y`
(`Irrational.lean`).  This file connects that normalization with the rational
theory of `Strip.lean` and proves Remark `rem:dichotomy`: the gap sequence has a
finite period if and only if the slope is rational.

* `mem_acceptedSet_iff_strip`, `acceptedPoints_eq_acceptedSet`, `tildeP_div` -- the
  two files talk about the same objects: for `a = α / β` the accepted set of
  `Irrational.lean` is the set `C` of `Strip.lean`, and the two projections differ
  by the factor `β` (footnote of Section 8).
* `invariant_eq_neg_mul_sInternal`, `sInternal_mem_W_iff` -- footnote of Section 8:
  for `a = α / β` the invariant of Section 4.1 is `r = −β · s(x, y)`, and
  `s ∈ W = [−aω, ω]` corresponds to `r ∈ [−ωβ, ωα]`.
* `exists_coprime_of_not_irrational` -- a positive rational slope is `α / β` with
  coprime positive integers.
* `set_main_theorem_slope`, `main_theorem_slope` -- Theorems `thm:setperiod` and
  `thm:main` in the normalization of Section 8.
* `orthProjReal`, `orthProjReal_on_line`, `orthProjReal_residual_orthogonal`,
  `orthProjReal_div` -- the orthogonal projection onto the line `y = a x`, for
  every real slope: the projected point lies on the line and its residual is
  orthogonal to the line; for `a = α / β` it is `orthProj` of `Euclidean.lean`.
* `euclidDist_unit_direction`, `orthProjReal_eq_smul`, `orthProjReal_toPlane_eq_smul`
  -- the signed position of a projected point along the line is `p̃ / √(1 + a²)`:
  the projected point is this multiple of the unit vector `(1, a) / √(1 + a²)` of
  the line.
* `orthProjReal_toPlane` -- the projection of a lattice point is
  `(p̃ / (1 + a²)) · (1, a)`.
* `orthProjReal_toPlane_fst_le_iff`, `orthProjReal_toPlane_fst_lt_iff`,
  `monotone_orthProjReal_fst_iff` -- `p̃` determines the order of the projected
  lattice points along the line.
* `orthProjReal_injective` -- for irrational `a` the projection is injective on
  `ℤ²` (Proposition `prop:irrational`, second claim).
* `euclidDist_orthProjReal` -- for every real slope, the Euclidean distance between
  two projected lattice points is the absolute difference of their values `p̃`,
  divided by `√(1 + a²)`.
* `dense_fract_orbit` -- the density observation of Section 8: for irrational `a`
  the orbit `{−a m mod 1 : m ∈ ℤ}` lies in `[0, 1)` and is dense there.
* `range_ell`, `ell_add_period_sub`, `projectedSet_add_period` -- Step 2 of the proof
  of Proposition `prop:irrational`: the enumeration `(ℓ_i)` of `Irrational.lean`
  lists the projected set `Λ_A`; if the gap sequence has the period `λ`, then
  `ℓ_{i+λ} − ℓ_i = σ` for all `i`, where `σ = ℓ_λ − ℓ_0 > 0`, and `Λ_A + σ = Λ_A`.
  The last two are steps of a proof by contradiction: by `prop_irrational` there
  is no such `λ`.
* `window_inter_range_add_mem`, `eq_zero_of_window_inter_range_add_mem`,
  `sInternal_eq_zero_iff` -- Step 3 of that proof: `A + v ⊆ A` gives
  `(W ∩ s(ℤ²)) + τ ⊆ W ∩ s(ℤ²)` for `τ = s(v)`; by the density of `s(ℤ²)` a
  real number `τ` with `(W ∩ s(ℤ²)) + τ ⊆ W` is `0`; and for irrational `a`,
  `s(v) = 0` only for `v = 0`.
* `no_period_of_irrational`, `no_period_euclidean_of_irrational` -- Proposition
  `prop:irrational` for every increasing enumeration of the projected set, and for
  the Euclidean gap sequence of every enumeration of the projected points in
  increasing order along the line.
* `exists_euclidean_enumeration_of_irrational` -- an enumeration as in
  `no_period_euclidean_of_irrational` exists, so that theorem is not vacuous.
* `exists_period_of_rational` -- Corollary `cor:finite` in the notation of
  Section 8.
* `period_dichotomy`, `period_dichotomy_multiset` -- Remark `rem:dichotomy` in the
  set and in the multiset convention.
* `exists_enumeration_projectedSet`, `exists_enumeration_acceptedSet` -- the
  enumerations of these statements exist for every positive slope and `ω > 0`, so
  the dichotomy is not vacuous.

The order along the line `y = a x` is the order of the first coordinate: the line is
not vertical.
-/

namespace CutAndProject

section Dichotomy

/-- The orthogonal projection onto the line `y = a x`, for a real slope `a`. -/
noncomputable def orthProjReal (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((v.1 + a * v.2) / (1 + a ^ 2), a * (v.1 + a * v.2) / (1 + a ^ 2))

/-- The projected point lies on the line `y = a x` of Proposition `prop:irrational`, for
every real slope `a`. -/
lemma orthProjReal_on_line (a : ℝ) (v : ℝ × ℝ) :
    (orthProjReal a v).2 = a * (orthProjReal a v).1 := by
  simp only [orthProjReal]
  ring

/-- The residual `v − orthProjReal a v` is orthogonal to the direction `(1, a)` of the line
`y = a x` of Proposition `prop:irrational`, for every real slope `a`. -/
lemma orthProjReal_residual_orthogonal (a : ℝ) (v : ℝ × ℝ) :
    (v.1 - (orthProjReal a v).1) * 1 + (v.2 - (orthProjReal a v).2) * a = 0 := by
  simp only [orthProjReal]
  field_simp
  ring

/-- For a rational slope, `orthProjReal` is the matrix formula of Section 2.2. -/
lemma orthProjReal_div (α β : ℕ) (hβ : 0 < β) (v : ℝ × ℝ) :
    orthProjReal ((α : ℝ) / (β : ℝ)) v = orthProj α β v := by
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hD : (0 : ℝ) < (α : ℝ) ^ 2 + (β : ℝ) ^ 2 := by positivity
  simp only [orthProjReal, orthProj]
  refine Prod.ext ?_ ?_ <;>
  · dsimp only
    field_simp
    ring

/-- The direction vector `(1, a) / √(1 + a²)` of the line `y = a x` has length `1`. -/
lemma euclidDist_unit_direction (a : ℝ) :
    euclidDist (0, 0) (1 / Real.sqrt (1 + a ^ 2), a / Real.sqrt (1 + a ^ 2)) = 1 := by
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hs : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt hpos.le
  have hsq : ((0 : ℝ) - 1 / Real.sqrt (1 + a ^ 2)) ^ 2 +
      (0 - a / Real.sqrt (1 + a ^ 2)) ^ 2 = 1 := by
    rw [zero_sub, zero_sub, neg_sq, neg_sq, div_pow, div_pow, hs, ← add_div, one_pow,
      div_self hpos.ne']
  rw [euclidDist, hsq, Real.sqrt_one]

/-- Proof of Proposition `prop:irrational`: the orthogonal projection of a point `(x, y)` of
the plane onto the line `y = a x` is `t · u` with the unit vector `u = (1, a) / √(1 + a²)`
of the line (`euclidDist_unit_direction`) and the signed position
`t = (x + a y) / √(1 + a²)`, for every real slope `a`. -/
theorem orthProjReal_eq_smul (a : ℝ) (v : ℝ × ℝ) :
    orthProjReal a v = ((v.1 + a * v.2) / Real.sqrt (1 + a ^ 2)) •
      ((1 : ℝ) / Real.sqrt (1 + a ^ 2), a / Real.sqrt (1 + a ^ 2)) := by
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hs : Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + a ^ 2) = 1 + a ^ 2 :=
    Real.mul_self_sqrt hpos.le
  simp only [orthProjReal, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [div_mul_div_comm, mul_one, hs]
  · dsimp only
    rw [div_mul_div_comm, hs, mul_comm]

/-- Section 8: the accepted set of `Irrational.lean` is the strip
`a (x − ω) ≤ y ≤ a x + ω`. -/
lemma mem_acceptedSet_iff_strip (a ω : ℝ) (z : ℤ × ℤ) :
    z ∈ Irrational.acceptedSet a ω ↔
      a * ((z.1 : ℝ) - ω) ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a * (z.1 : ℝ) + ω := by
  rw [Irrational.mem_acceptedSet_iff, Irrational.mem_W_iff]
  simp only [Irrational.sInternal]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The strip of Section 2 is the strip of Section 8 for the slope `a = α / β`. -/
lemma acceptedPoints_eq_acceptedSet (α β : ℕ) (ω : ℝ) :
    acceptedPoints α β ω = Irrational.acceptedSet ((α : ℝ) / (β : ℝ)) ω := by
  ext z
  rw [mem_acceptedSet_iff_strip]
  rfl

/-- Footnote of Section 8: the two normalizations of `p̃` differ by the factor `β`. -/
lemma tildeP_div (α β : ℕ) (hβ : 0 < β) (z : ℤ × ℤ) :
    Irrational.tildeP ((α : ℝ) / (β : ℝ)) z = (ptilde α β z : ℝ) / (β : ℝ) := by
  have hβ' : (β : ℝ) ≠ 0 := by exact_mod_cast hβ.ne'
  simp only [Irrational.tildeP, ptilde]
  push_cast
  field_simp

/-- **Footnote of Section 8.**  For the slope `a = α / β` the invariant of Section 4.1 is
`r = αx − βy = −β · s(x, y)`. -/
lemma invariant_eq_neg_mul_sInternal (α β : ℕ) (hβ : 0 < β) (z : ℤ × ℤ) :
    ((invariant α β z : ℤ) : ℝ) = -(β : ℝ) * Irrational.sInternal ((α : ℝ) / (β : ℝ)) z := by
  have hβ' : (β : ℝ) ≠ 0 := by exact_mod_cast hβ.ne'
  simp only [invariant, Irrational.sInternal]
  push_cast
  field_simp
  ring

/-- **Footnote of Section 8.**  For the slope `a = α / β`, `s ∈ W = [−aω, ω]` corresponds to
`r ∈ [−ωβ, ωα]`. -/
lemma sInternal_mem_W_iff (α β : ℕ) (hβ : 0 < β) (ω : ℝ) (z : ℤ × ℤ) :
    Irrational.sInternal ((α : ℝ) / (β : ℝ)) z ∈ Irrational.W ((α : ℝ) / (β : ℝ)) ω ↔
      -(ω * β) ≤ ((invariant α β z : ℤ) : ℝ) ∧ ((invariant α β z : ℤ) : ℝ) ≤ ω * α := by
  rw [← mem_acceptedPoints_iff α β hβ, acceptedPoints_eq_acceptedSet]
  rfl

/-- A positive rational slope is `α / β` with coprime positive integers. -/
lemma exists_coprime_of_not_irrational {a : ℝ} (ha : ¬ Irrational a) (ha_pos : 0 < a) :
    ∃ α β : ℕ, Nat.Coprime α β ∧ 0 < α ∧ 0 < β ∧ a = (α : ℝ) / (β : ℝ) := by
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational ha
  have hq : 0 < q := by exact_mod_cast ha_pos
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have htoNat : q.num.toNat = q.num.natAbs := by omega
  refine ⟨q.num.toNat, q.den, ?_, by omega, q.den_pos, ?_⟩
  · rw [htoNat]
    exact q.reduced
  · have hcast : ((q.num.toNat : ℕ) : ℝ) = ((q.num : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [hcast]
    exact Rat.cast_def q

/-- For the slope `α / β`, the projected set of Section 8 is the set of projected values
`p̃ = βx + αy` of Section 2, divided by `β`. -/
private lemma projectedSet_div (α β : ℕ) (hβ : 0 < β) (ω : ℝ) :
    Irrational.projectedSet ((α : ℝ) / (β : ℝ)) ω =
      (fun n : ℤ => (n : ℝ) / (β : ℝ)) '' (ptilde α β '' acceptedPoints α β ω) := by
  rw [Irrational.projectedSet, ← acceptedPoints_eq_acceptedSet, Set.image_image]
  exact Set.image_congr fun z _ => tildeP_div α β hβ z

/-- **Theorem `thm:setperiod` in the normalization of Section 8**: for the slope `α / β`,
every increasing enumeration of `Irrational.projectedSet` has the minimal gap period
`eq:setformula`. -/
theorem set_main_theorem_slope (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (s : ℤ → ℝ) (hs : StrictMono s)
    (hrange : Set.range s = Irrational.projectedSet ((α : ℝ) / (β : ℝ)) ω) :
    HasPeriodLengthOf (fun i => s (i + 1) - s i) (setPeriod α β ω) := by
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hinj := intCast_div_injective hβ'.ne'
  rw [projectedSet_div α β hβ] at hrange
  -- every value `s i` is `s₀ i / β` with a projected value `s₀ i` of Section 2
  have hmem : ∀ i, ∃ p ∈ ptilde α β '' acceptedPoints α β ω, (p : ℝ) / (β : ℝ) = s i :=
    fun i => (Set.ext_iff.mp hrange (s i)).mp (Set.mem_range_self i)
  choose s₀ hs₀mem hs₀ using hmem
  have hs₀mono : StrictMono s₀ := by
    intro i j hij
    have := hs hij
    rw [← hs₀ i, ← hs₀ j, div_lt_div_iff_of_pos_right hβ'] at this
    exact_mod_cast this
  have hs₀range : Set.range s₀ = ptilde α β '' acceptedPoints α β ω := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact hs₀mem i
    · intro hp
      obtain ⟨i, hi⟩ : (p : ℝ) / (β : ℝ) ∈ Set.range s := by
        rw [hrange]
        exact ⟨p, hp, rfl⟩
      exact ⟨i, hinj ((hs₀ i).trans hi)⟩
  -- the gap of `s` is the integer gap of `s₀`, divided by `β`
  have hgap : (fun i => s (i + 1) - s i) =
      fun i => ((s₀ (i + 1) - s₀ i : ℤ) : ℝ) / (β : ℝ) := by
    funext i
    rw [← hs₀ (i + 1), ← hs₀ i, Int.cast_sub, sub_div]
  rw [hgap, hasPeriodLengthOf_comp_injective hinj, hasPeriodLengthOf_iff_hasPeriodLength]
  exact set_main_theorem_strip α β h hβ ω h_ω s₀ hs₀mono hs₀range

/-- **Theorem `thm:main` in the normalization of Section 8.** -/
theorem main_theorem_slope (α β : ℕ) (h : Nat.Coprime α β) (hβ : 0 < β) (ω : ℝ)
    (h_ω : 0 ≤ ω) (e : ℤ ≃ {z : ℤ × ℤ // z ∈ Irrational.acceptedSet ((α : ℝ) / (β : ℝ)) ω})
    (he : Monotone (fun i => Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e i))) :
    HasPeriodLengthOf
      (fun i => Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e (i + 1)) -
        Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e i))
      (multisetPeriod α β ω) := by
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  -- the same enumeration, read as an enumeration of the set `C` of Section 2
  let e' : ℤ ≃ {z : ℤ × ℤ // z ∈ acceptedPoints α β ω} :=
    e.trans (Equiv.setCongr (acceptedPoints_eq_acceptedSet α β ω).symm)
  have hval : ∀ i, ((e' i : {z : ℤ × ℤ // z ∈ acceptedPoints α β ω}) : ℤ × ℤ) = e i :=
    fun _ => rfl
  have he' : Monotone (fun i => ptilde α β (e' i)) := by
    intro i j hij
    have := he hij
    simp only [tildeP_div α β hβ, div_le_div_iff_of_pos_right hβ', Int.cast_le] at this
    simpa only [hval] using this
  -- the gap is the integer gap of Section 2, divided by `β`
  have hgap : (fun i => Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e (i + 1)) -
      Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e i)) =
      fun i => ((ptilde α β (e' (i + 1)) - ptilde α β (e' i) : ℤ) : ℝ) / (β : ℝ) := by
    funext i
    rw [tildeP_div α β hβ, tildeP_div α β hβ, hval, hval, Int.cast_sub, sub_div]
  rw [hgap, hasPeriodLengthOf_comp_injective (intCast_div_injective hβ'.ne'),
    hasPeriodLengthOf_iff_hasPeriodLength]
  exact main_theorem_strip α β h hβ ω h_ω e' he'

/-- The projection of a lattice point onto the line `y = a x` is
`(p̃ / (1 + a²)) · (1, a)`. -/
lemma orthProjReal_toPlane (a : ℝ) (z : ℤ × ℤ) :
    orthProjReal a (toPlane z) =
      (Irrational.tildeP a z / (1 + a ^ 2), a * Irrational.tildeP a z / (1 + a ^ 2)) := rfl

/-- Proof of Proposition `prop:irrational`: the signed position of the projection of a
lattice point along the line `y = a x` is `p̃ / √(1 + a²)`. -/
theorem orthProjReal_toPlane_eq_smul (a : ℝ) (z : ℤ × ℤ) :
    orthProjReal a (toPlane z) = (Irrational.tildeP a z / Real.sqrt (1 + a ^ 2)) •
      ((1 : ℝ) / Real.sqrt (1 + a ^ 2), a / Real.sqrt (1 + a ^ 2)) :=
  orthProjReal_eq_smul a (toPlane z)

/-- Proof of Proposition `prop:irrational`: `p̃` determines the order of the projected
lattice points along the line `y = a x`, for every real slope `a`: their first coordinates
compare as their values `p̃`. -/
lemma orthProjReal_toPlane_fst_le_iff (a : ℝ) (z w : ℤ × ℤ) :
    (orthProjReal a (toPlane z)).1 ≤ (orthProjReal a (toPlane w)).1 ↔
      Irrational.tildeP a z ≤ Irrational.tildeP a w := by
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  rw [orthProjReal_toPlane, orthProjReal_toPlane]
  exact div_le_div_iff_of_pos_right hpos

/-- Strict version of `orthProjReal_toPlane_fst_le_iff`. -/
lemma orthProjReal_toPlane_fst_lt_iff (a : ℝ) (z w : ℤ × ℤ) :
    (orthProjReal a (toPlane z)).1 < (orthProjReal a (toPlane w)).1 ↔
      Irrational.tildeP a z < Irrational.tildeP a w := by
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  rw [orthProjReal_toPlane, orthProjReal_toPlane]
  exact div_lt_div_iff_of_pos_right hpos

/-- The real-slope form of `monotone_orthProj_fst_iff`: the projections of a sequence of
lattice points have nondecreasing first coordinates, i.e. are in nondecreasing order along
the line `y = a x`, if and only if the sequence is in nondecreasing order of `p̃`. -/
lemma monotone_orthProjReal_fst_iff (a : ℝ) (f : ℤ → ℤ × ℤ) :
    Monotone (fun i => (orthProjReal a (toPlane (f i))).1) ↔
      Monotone (fun i => Irrational.tildeP a (f i)) := by
  constructor
  · intro hf i j hij
    exact (orthProjReal_toPlane_fst_le_iff a _ _).mp (hf hij)
  · intro hf i j hij
    exact (orthProjReal_toPlane_fst_le_iff a _ _).mpr (hf hij)

/-- **Proposition `prop:irrational`, second claim.**  For irrational slope the orthogonal
projection is injective on `ℤ²`. -/
theorem orthProjReal_injective (a : ℝ) (ha : Irrational a) :
    Function.Injective (fun z : ℤ × ℤ => orthProjReal a (toPlane z)) := by
  intro z w hzw
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have h1 : Irrational.tildeP a z / (1 + a ^ 2) = Irrational.tildeP a w / (1 + a ^ 2) := by
    simpa only [orthProjReal_toPlane] using congrArg Prod.fst hzw
  exact Irrational.tildeP_injective a ha ((div_left_inj' hpos.ne').mp h1)

/-- Proof of Proposition `prop:irrational`: the Euclidean distance between two projected
lattice points is the absolute difference of their values `p̃`, divided by `√(1 + a²)`, for
every real slope `a`. -/
theorem euclidDist_orthProjReal (a : ℝ) (z w : ℤ × ℤ) :
    euclidDist (orthProjReal a (toPlane z)) (orthProjReal a (toPlane w)) =
      |Irrational.tildeP a z - Irrational.tildeP a w| / Real.sqrt (1 + a ^ 2) := by
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hs : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt hpos.le
  -- the difference of the projected points is `((p̃ z − p̃ w) / (1 + a²)) · (1, a)`
  have hsq : (Irrational.tildeP a z / (1 + a ^ 2) - Irrational.tildeP a w / (1 + a ^ 2)) ^ 2 +
      (a * Irrational.tildeP a z / (1 + a ^ 2) - a * Irrational.tildeP a w / (1 + a ^ 2)) ^ 2 =
      (|Irrational.tildeP a z - Irrational.tildeP a w| / Real.sqrt (1 + a ^ 2)) ^ 2 := by
    rw [div_pow, sq_abs, hs]
    field_simp
  simp only [euclidDist, orthProjReal_toPlane]
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- The enumeration `Irrational.ell` takes exactly the values of the projected set. -/
lemma range_ell (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a) (hω : 0 < ω) :
    Set.range (Irrational.ell a ω ha ha_pos hω) = Irrational.projectedSet a ω := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Irrational.enumerate a ω ha ha_pos hω) i).2
  · intro hp
    obtain ⟨i, hi⟩ := (Irrational.enumerate a ω ha ha_pos hω).surjective ⟨p, hp⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-! ### Section 8: the density observation and the steps of the proof of Proposition
`prop:irrational` -/

/-- **Section 8, density observation** ("the orbit `{−a m mod 1 : m ∈ ℤ}` is dense in
`[0, 1)`").  For irrational `a`, the fractional parts of the numbers `−a m`, `m ∈ ℤ`, lie in
`[0, 1)`, and every point of `[0, 1)` lies in the closure of their set. -/
theorem dense_fract_orbit (a : ℝ) (ha : Irrational a) :
    Set.range (fun m : ℤ => Int.fract (-a * (m : ℝ))) ⊆ Set.Ico 0 1 ∧
      Set.Ico (0 : ℝ) 1 ⊆ closure (Set.range (fun m : ℤ => Int.fract (-a * (m : ℝ)))) := by
  constructor
  · rintro _ ⟨m, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    -- an open interval inside `(0, 1)` and inside the `ε`-neighbourhood of `x`
    have hlt : max 0 (x - ε) < min 1 (x + ε) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨one_pos, by linarith [hx.1]⟩, by linarith [hx.2], by linarith⟩
    obtain ⟨_, ⟨z, rfl⟩, hy1, hy2⟩ :=
      (Irrational.dense_internal_image a ha).exists_mem_open
        (isOpen_Ioo (a := max 0 (x - ε)) (b := min 1 (x + ε))) (Set.nonempty_Ioo.mpr hlt)
    rw [max_lt_iff] at hy1
    rw [lt_min_iff] at hy2
    -- `s(z) = z.2 − a z.1` lies in `(0, 1)`, so it is the fractional part of `−a z.1`
    have hfr : Int.fract (-a * (z.1 : ℝ)) = Irrational.sInternal a z := by
      have h1 : -a * (z.1 : ℝ) = Irrational.sInternal a z - (z.2 : ℝ) := by
        simp only [Irrational.sInternal]
        ring
      rw [h1, Int.fract_sub_intCast]
      exact Int.fract_eq_self.mpr ⟨hy1.1.le, hy2.1⟩
    refine ⟨_, ⟨z.1, rfl⟩, ?_⟩
    change dist x (Int.fract (-a * (z.1 : ℝ))) < ε
    rw [hfr, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- A sequence with `F (j + 1) = F j` for all `j` is constant: `F i = F 0`. -/
private lemma apply_eq_apply_zero_of_succ {F : ℤ → ℝ} (h : ∀ j, F (j + 1) = F j) (i : ℤ) :
    F i = F 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [h, ih]
  | pred n ih =>
    have h1 := h (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h1
    rw [← h1, ih]

/-- **Proof of Proposition `prop:irrational`, Step 2**: if the gap sequence has the period
`λ`, the sum `σ` of `λ` consecutive gaps does not depend on the start,
`ℓ_{i+λ} − ℓ_i = ℓ_λ − ℓ_0` for all `i`.  This is a step of a proof by contradiction: by
`Irrational.prop_irrational` the gap sequence has no period, so no `λ` satisfies `hp`. -/
theorem ell_add_period_sub (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a) (hω : 0 < ω) (lam : ℕ)
    (hp : 0 < lam ∧ Function.Periodic (Irrational.gap a ω ha ha_pos hω) (lam : ℤ)) (i : ℤ) :
    Irrational.ell a ω ha ha_pos hω (i + lam) - Irrational.ell a ω ha ha_pos hω i =
      Irrational.ell a ω ha ha_pos hω lam - Irrational.ell a ω ha ha_pos hω 0 := by
  have hstep : ∀ j : ℤ,
      Irrational.ell a ω ha ha_pos hω (j + 1 + lam) - Irrational.ell a ω ha ha_pos hω (j + 1) =
        Irrational.ell a ω ha ha_pos hω (j + lam) - Irrational.ell a ω ha ha_pos hω j := by
    intro j
    have hg := hp.2 j
    simp only [Irrational.gap] at hg
    rw [add_right_comm]
    linarith
  have h0 := apply_eq_apply_zero_of_succ
    (F := fun j => Irrational.ell a ω ha ha_pos hω (j + lam) - Irrational.ell a ω ha ha_pos hω j)
    hstep i
  rw [h0, zero_add]

/-- **Proof of Proposition `prop:irrational`, Step 2**: if the gap sequence has the period
`λ`, then `σ = ℓ_λ − ℓ_0` is positive and `Λ_A + σ = Λ_A`.  This is a step of a proof by
contradiction: by `Irrational.prop_irrational` the gap sequence has no period, so no `λ`
satisfies `hp`. -/
theorem projectedSet_add_period (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a) (hω : 0 < ω)
    (lam : ℕ) (hp : 0 < lam ∧ Function.Periodic (Irrational.gap a ω ha ha_pos hω) (lam : ℤ)) :
    0 < Irrational.ell a ω ha ha_pos hω lam - Irrational.ell a ω ha ha_pos hω 0 ∧
      (fun x => x + (Irrational.ell a ω ha ha_pos hω lam - Irrational.ell a ω ha ha_pos hω 0)) ''
        Irrational.projectedSet a ω = Irrational.projectedSet a ω := by
  have hlam : (0 : ℤ) < (lam : ℤ) := by exact_mod_cast hp.1
  refine ⟨sub_pos.mpr (Irrational.ell_strictMono a ω ha ha_pos hω hlam), ?_⟩
  rw [← range_ell a ω ha ha_pos hω]
  ext y
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i + lam, ?_⟩
    have := ell_add_period_sub a ω ha ha_pos hω lam hp i
    linarith
  · rintro ⟨j, rfl⟩
    refine ⟨_, ⟨j - lam, rfl⟩, ?_⟩
    have := ell_add_period_sub a ω ha ha_pos hω lam hp (j - lam)
    rw [sub_add_cancel] at this
    change Irrational.ell a ω ha ha_pos hω (j - lam) + _ = _
    linarith

/-- **Proof of Proposition `prop:irrational`, Step 3**: the forward inclusion `A + v ⊆ A`
reads `(W ∩ s(ℤ²)) + τ ⊆ W ∩ s(ℤ²)` in internal coordinates, where `τ = s(v)`. -/
theorem window_inter_range_add_mem (a ω : ℝ) (v : ℤ × ℤ)
    (hv : ∀ z ∈ Irrational.acceptedSet a ω, z + v ∈ Irrational.acceptedSet a ω) (t : ℝ)
    (ht : t ∈ Irrational.W a ω ∩ Set.range (Irrational.sInternal a)) :
    t + Irrational.sInternal a v ∈ Irrational.W a ω ∩ Set.range (Irrational.sInternal a) := by
  obtain ⟨htW, z, rfl⟩ := ht
  have hadd : Irrational.sInternal a (z + v) =
      Irrational.sInternal a z + Irrational.sInternal a v := by
    simp only [Irrational.sInternal, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  refine ⟨?_, z + v, hadd⟩
  rw [← hadd]
  exact hv z htW

/-- **Proof of Proposition `prop:irrational`, Step 3**: by the density of `s(ℤ²)`, a real
number `τ` with `(W ∩ s(ℤ²)) + τ ⊆ W` is zero. -/
theorem eq_zero_of_window_inter_range_add_mem (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a)
    (hω : 0 < ω) (τ : ℝ)
    (h : ∀ t ∈ Irrational.W a ω ∩ Set.range (Irrational.sInternal a), t + τ ∈ Irrational.W a ω) :
    τ = 0 := by
  have hd := Irrational.dense_internal_image a ha
  have haω : 0 < a * ω := mul_pos ha_pos hω
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- `τ < 0`: a point of `s(ℤ²)` near the lower end `−aω` leaves `W`
    have hlt : -(a * ω) < min ω (-(a * ω) - τ) := by
      rw [lt_min_iff]
      constructor <;> linarith
    obtain ⟨t, htr, ht1, ht2⟩ := hd.exists_mem_open
      (isOpen_Ioo (a := -(a * ω)) (b := min ω (-(a * ω) - τ))) (Set.nonempty_Ioo.mpr hlt)
    rw [lt_min_iff] at ht2
    have hmem := h t ⟨⟨ht1.le, ht2.1.le⟩, htr⟩
    have := hmem.1
    linarith
  · -- `τ > 0`: a point of `s(ℤ²)` near the upper end `ω` leaves `W`
    have hlt : max (-(a * ω)) (ω - τ) < ω := by
      rw [max_lt_iff]
      constructor <;> linarith
    obtain ⟨t, htr, ht1, ht2⟩ := hd.exists_mem_open
      (isOpen_Ioo (a := max (-(a * ω)) (ω - τ)) (b := ω)) (Set.nonempty_Ioo.mpr hlt)
    rw [max_lt_iff] at ht1
    have hmem := h t ⟨⟨ht1.1.le, ht2.le⟩, htr⟩
    have := hmem.2
    linarith

/-- **Proof of Proposition `prop:irrational`, Step 3**: `τ = 0` means `n = a m`, and for
irrational `a` this forces `m = n = 0`.  For irrational `a`, the internal coordinate
`s(v) = n − a m` of a lattice vector `v = (m, n)` vanishes only for `v = 0`. -/
theorem sInternal_eq_zero_iff (a : ℝ) (ha : Irrational a) (v : ℤ × ℤ) :
    Irrational.sInternal a v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    simp only [Irrational.sInternal] at h0
    have hm : v.1 = 0 := by
      by_contra hm
      have hm' : (v.1 : ℝ) ≠ 0 := by exact_mod_cast hm
      apply ha
      refine ⟨(v.2 : ℚ) / (v.1 : ℚ), ?_⟩
      push_cast
      rw [div_eq_iff hm']
      linarith
    have hn : v.2 = 0 := by
      rw [hm] at h0
      have : (v.2 : ℝ) = 0 := by
        rw [Int.cast_zero, mul_zero, sub_zero] at h0
        exact h0
      exact_mod_cast this
    exact Prod.ext hm hn
  · rintro rfl
    simp only [Irrational.sInternal, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero,
      sub_zero]

/-- **Proposition `prop:irrational` for every enumeration.**  For irrational slope, the gap
sequence of every increasing enumeration of the projected set has no period. -/
theorem no_period_of_irrational (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a) (hω : 0 < ω)
    (s : ℤ → ℝ) (hs : StrictMono s) (hrange : Set.range s = Irrational.projectedSet a ω) :
    ¬ ∃ L : ℕ, 0 < L ∧ Function.Periodic (fun i => s (i + 1) - s i) (L : ℤ) := by
  rintro ⟨L, hL⟩
  -- `s` is the enumeration `ℓ` of `Irrational.lean`, up to a shift of the index
  obtain ⟨k, hk⟩ := exists_shift_of_strictMono hs (Irrational.ell_strictMono a ω ha ha_pos hω)
    (hrange.trans (range_ell a ω ha ha_pos hω).symm)
  have hgap : (fun i => s (i + 1) - s i) =
      fun i => Irrational.gap a ω ha ha_pos hω (i + k) := by
    funext i
    rw [hk (i + 1), hk i, Irrational.gap, add_right_comm]
  rw [hgap, periodic_shift (Irrational.gap a ω ha ha_pos hω) k L] at hL
  exact Irrational.prop_irrational a ω ha ha_pos hω ⟨L, hL⟩

/-- For rational slope, the gap sequence of every increasing enumeration of the projected
set has a period (Corollary `cor:finite`, in the notation of Section 8). -/
theorem exists_period_of_rational (a ω : ℝ) (ha : ¬ Irrational a) (ha_pos : 0 < a)
    (hω : 0 ≤ ω) (s : ℤ → ℝ) (hs : StrictMono s)
    (hrange : Set.range s = Irrational.projectedSet a ω) :
    ∃ L : ℕ, 0 < L ∧ Function.Periodic (fun i => s (i + 1) - s i) (L : ℤ) := by
  obtain ⟨α, β, h, -, hβ, rfl⟩ := exists_coprime_of_not_irrational ha ha_pos
  exact ⟨setPeriod α β ω, (set_main_theorem_slope α β h hβ ω hω s hs hrange).1⟩

/-- For every positive slope the projected set has an increasing enumeration by `ℤ`. -/
theorem exists_enumeration_projectedSet (a ω : ℝ) (ha_pos : 0 < a) (hω : 0 < ω) :
    ∃ s : ℤ → ℝ, StrictMono s ∧ Set.range s = Irrational.projectedSet a ω := by
  by_cases ha : Irrational a
  · exact ⟨Irrational.ell a ω ha ha_pos hω, Irrational.ell_strictMono a ω ha ha_pos hω,
      range_ell a ω ha ha_pos hω⟩
  · obtain ⟨α, β, h, -, hβ, rfl⟩ := exists_coprime_of_not_irrational ha ha_pos
    have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
    obtain ⟨s, hs, hrange⟩ := exists_strip_set_enumeration α β h hβ ω hω.le
    refine ⟨fun i => (s i : ℝ) / (β : ℝ), fun i j hij => ?_, ?_⟩
    · exact div_lt_div_of_pos_right (by exact_mod_cast hs hij) hβ'
    · rw [projectedSet_div α β hβ, ← hrange, ← Set.range_comp]
      rfl

/-- For every positive slope the accepted set has an enumeration by `ℤ` in nondecreasing
order of the projection. -/
theorem exists_enumeration_acceptedSet (a ω : ℝ) (ha_pos : 0 < a) (hω : 0 < ω) :
    ∃ e : ℤ ≃ {z : ℤ × ℤ // z ∈ Irrational.acceptedSet a ω},
      Monotone (fun i => Irrational.tildeP a (e i)) := by
  by_cases ha : Irrational a
  · -- `p̃` is a bijection from the accepted set onto the projected set
    let E : {z : ℤ × ℤ // z ∈ Irrational.acceptedSet a ω} ≃ Irrational.projectedSet a ω :=
      Equiv.Set.imageOfInjOn (Irrational.tildeP a) (Irrational.acceptedSet a ω)
        (Irrational.tildeP_injOn_acceptedSet a ω ha)
    have hE : ∀ q : Irrational.projectedSet a ω, Irrational.tildeP a (E.symm q) = q :=
      fun q => congrArg Subtype.val (E.apply_symm_apply q)
    refine ⟨(Irrational.enumerate a ω ha ha_pos hω).toEquiv.trans E.symm, fun i j hij => ?_⟩
    change Irrational.tildeP a (E.symm (Irrational.enumerate a ω ha ha_pos hω i)) ≤
      Irrational.tildeP a (E.symm (Irrational.enumerate a ω ha ha_pos hω j))
    rw [hE, hE]
    exact (Irrational.enumerate a ω ha ha_pos hω).monotone hij
  · obtain ⟨α, β, h, -, hβ, rfl⟩ := exists_coprime_of_not_irrational ha ha_pos
    have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
    obtain ⟨e, he⟩ := exists_strip_enumeration α β h hβ ω hω.le
    refine ⟨e.trans (Equiv.setCongr (acceptedPoints_eq_acceptedSet α β ω)), fun i j hij => ?_⟩
    change Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e i) ≤
      Irrational.tildeP ((α : ℝ) / (β : ℝ)) (e j)
    rw [tildeP_div α β hβ, tildeP_div α β hβ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast he hij) hβ'.le

/-- **Remark `rem:dichotomy` (period dichotomy), set convention.**  For a positive slope
`a` and `ω > 0`, the gap sequence has a finite period if and only if `a` is rational. -/
theorem period_dichotomy (a ω : ℝ) (ha_pos : 0 < a) (hω : 0 < ω)
    (s : ℤ → ℝ) (hs : StrictMono s) (hrange : Set.range s = Irrational.projectedSet a ω) :
    (∃ L : ℕ, 0 < L ∧ Function.Periodic (fun i => s (i + 1) - s i) (L : ℤ)) ↔ ¬ Irrational a :=
  ⟨fun hL ha => no_period_of_irrational a ω ha ha_pos hω s hs hrange hL,
    fun ha => exists_period_of_rational a ω ha ha_pos hω.le s hs hrange⟩

/-- **Remark `rem:dichotomy` (period dichotomy), multiset convention.** -/
theorem period_dichotomy_multiset (a ω : ℝ) (ha_pos : 0 < a) (hω : 0 < ω)
    (e : ℤ ≃ {z : ℤ × ℤ // z ∈ Irrational.acceptedSet a ω})
    (he : Monotone (fun i => Irrational.tildeP a (e i))) :
    (∃ L : ℕ, 0 < L ∧ Function.Periodic
        (fun i => Irrational.tildeP a (e (i + 1)) - Irrational.tildeP a (e i)) (L : ℤ)) ↔
      ¬ Irrational a := by
  constructor
  · -- irrational slope: `p̃` is injective, so `i ↦ p̃ (e i)` enumerates the projected set
    intro hL ha
    have hinj : Function.Injective (fun i => Irrational.tildeP a (e i)) :=
      (Irrational.tildeP_injective a ha).comp (Subtype.val_injective.comp e.injective)
    have hrange : Set.range (fun i => Irrational.tildeP a (e i)) =
        Irrational.projectedSet a ω := by
      ext p
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, (e i).2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e.symm ⟨z, hz⟩, by simp⟩
    exact no_period_of_irrational a ω ha ha_pos hω _ (he.strictMono_of_injective hinj) hrange hL
  · intro ha
    obtain ⟨α, β, h, -, hβ, rfl⟩ := exists_coprime_of_not_irrational ha ha_pos
    exact ⟨multisetPeriod α β ω, (main_theorem_slope α β h hβ ω hω.le e he).1⟩

/-- Proposition `prop:irrational` for the Euclidean gap sequence. -/
theorem no_period_euclidean_of_irrational (a ω : ℝ) (ha : Irrational a) (ha_pos : 0 < a)
    (hω : 0 < ω) (g : ℤ → ℝ × ℝ) (hg : StrictMono (fun i => (g i).1))
    (hrange : Set.range g =
      (fun z : ℤ × ℤ => orthProjReal a (toPlane z)) '' Irrational.acceptedSet a ω) :
    ¬ ∃ L : ℕ, 0 < L ∧ Function.Periodic (fun i => euclidDist (g (i + 1)) (g i)) (L : ℤ) := by
  rintro ⟨L, hL⟩
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  -- every point `g i` is the projection of an accepted lattice point `z i`
  have hmem : ∀ i, ∃ z ∈ Irrational.acceptedSet a ω, orthProjReal a (toPlane z) = g i :=
    fun i => (Set.ext_iff.mp hrange (g i)).mp (Set.mem_range_self i)
  choose z hz hgz using hmem
  -- `s i = p̃ (z i)` enumerates the projected set in increasing order
  have hs : StrictMono (fun i => Irrational.tildeP a (z i)) := by
    intro i j hij
    have := hg hij
    simp only [← hgz] at this
    exact (orthProjReal_toPlane_fst_lt_iff a (z i) (z j)).mp this
  have hsrange : Set.range (fun i => Irrational.tildeP a (z i)) =
      Irrational.projectedSet a ω := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨z i, hz i, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hi⟩ : orthProjReal a (toPlane w) ∈ Set.range g := by
        rw [hrange]
        exact ⟨w, hw, rfl⟩
      rw [← hgz i] at hi
      exact ⟨i, congrArg (Irrational.tildeP a) (orthProjReal_injective a ha hi)⟩
  -- the Euclidean gap is the gap of `s`, divided by `√(1 + a²)`
  have hgap : (fun i => euclidDist (g (i + 1)) (g i)) =
      fun i => (Irrational.tildeP a (z (i + 1)) - Irrational.tildeP a (z i)) /
        Real.sqrt (1 + a ^ 2) := by
    funext i
    rw [← hgz (i + 1), ← hgz i, euclidDist_orthProjReal,
      abs_of_pos (sub_pos.mpr (hs (by omega)))]
  have hinj : Function.Injective (fun x : ℝ => x / Real.sqrt (1 + a ^ 2)) :=
    fun _ _ hxy => (div_left_inj' (Real.sqrt_pos.mpr hpos).ne').mp hxy
  rw [hgap] at hL
  exact no_period_of_irrational a ω ha ha_pos hω _ hs hsrange
    ⟨L, hL.1, (periodic_comp_injective hinj _ L).mp hL.2⟩

/-- An enumeration as in `no_period_euclidean_of_irrational` exists: for irrational slope
the orthogonal projections of the accepted lattice points of Proposition `prop:irrational`
have an enumeration by `ℤ` in increasing order along the line `y = a x`. -/
theorem exists_euclidean_enumeration_of_irrational (a ω : ℝ) (ha : Irrational a)
    (ha_pos : 0 < a) (hω : 0 < ω) :
    ∃ g : ℤ → ℝ × ℝ, StrictMono (fun i => (g i).1) ∧
      Set.range g =
        (fun z : ℤ × ℤ => orthProjReal a (toPlane z)) '' Irrational.acceptedSet a ω := by
  obtain ⟨s, hs, hrange⟩ := exists_enumeration_projectedSet a ω ha_pos hω
  -- every value `s i` is the projection `p̃ (z i)` of an accepted lattice point `z i`
  have hmem : ∀ i, ∃ z ∈ Irrational.acceptedSet a ω, Irrational.tildeP a z = s i := fun i =>
    (Set.ext_iff.mp hrange (s i)).mp (Set.mem_range_self i)
  choose z hz hsz using hmem
  refine ⟨fun i => orthProjReal a (toPlane (z i)), fun i j hij => ?_, ?_⟩
  · -- the order along the line is the order of `p̃` (`orthProjReal_toPlane_fst_lt_iff`)
    refine (orthProjReal_toPlane_fst_lt_iff a (z i) (z j)).mpr ?_
    rw [hsz, hsz]
    exact hs hij
  · ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨z i, hz i, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hi⟩ : Irrational.tildeP a w ∈ Set.range s := by
        rw [hrange]
        exact ⟨w, hw, rfl⟩
      refine ⟨i, ?_⟩
      -- `p̃` is injective for irrational slope, so `z i = w`
      change orthProjReal a (toPlane (z i)) = orthProjReal a (toPlane w)
      rw [Irrational.tildeP_injective a ha ((hsz i).trans hi)]

end Dichotomy

end CutAndProject
