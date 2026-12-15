import P.ExistsSimultaneousValuationWitness_M02833

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open Polynomial

variable {L P : Type} [Field L] [CharZero L] [CommRing P] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

abbrev analytic_jet_coordinates (T : Fin (n + 1) → L) : Fin n → L := fun i => T i.succ
def rational_polynomial_eval {σ : Type} (T : σ → L) : MvPolynomial σ ℚ →+* L :=
  (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
@[simp] theorem rational_eval_eq_aeval {σ : Type} (T : σ → L) (f : MvPolynomial σ ℚ) : rational_polynomial_eval T f = MvPolynomial.aeval T f := rfl
theorem rational_eval_mem {σ S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (hq : ∀ q : ℚ, (q : L) ∈ A) (f : MvPolynomial σ ℚ) : rational_polynomial_eval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hq a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using hx i)
theorem fraction_field_image_eval {σ : Type} {y y' : σ → L} (h : AlgebraicIndependent ℚ y') (h1 : ∀ i, y' i = y i ∨ y' i = (y i)⁻¹) :
    IsFractionFieldImage (matrix_submodule y) (rational_polynomial_eval y') := by
  refine fraction_field_image_of_mem_closure (algebraicIndependent_iff_injective_aeval.1 h) (rational_eval_mem _ (fun i => ?_) (SubfieldClass.ratCast_mem _))
    fun i => ?_
  · rcases h1 i with e | e <;> rw [e]
    exacts [mem_matrix_submodule y i, inv_mem (mem_matrix_submodule y i)]
  · have : y' i ∈ Subfield.closure (Set.range (rational_polynomial_eval y')) := Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
    rcases h1 i with e | e <;> rw [e] at this
    exacts [this, inv_mem_iff.1 this]
theorem is_unit_nat_cast_mv_polynomial {σ : Type} (m : ℕ) (h : m ≠ 0) : IsUnit (m : MvPolynomial σ ℚ) := by
  simpa using (Ne.isUnit (Nat.cast_ne_zero.2 h : (m : ℚ) ≠ 0)).map (MvPolynomial.C (σ := σ) (R := ℚ))

structure SmallParameterValuation (T : Fin (n + 1) → L) (O : ValuationSubring L) : Prop where
  ne : T 0 ≠ 0
  lt : O.valuation (T 0) < 1
  one : ∀ c ∈ matrix_submodule (analytic_jet_coordinates T), c ≠ 0 → O.valuation c = 1

theorem SmallParameterValuation.pow_mul_mem_of_span_mul_le (h : SmallParameterValuation T O) {c : L} (hc : c ∈ matrix_submodule (analytic_jet_coordinates T)) : c ∈ O := by
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 (h.one c hc h0).le
theorem SmallParameterValuation.eq (h : SmallParameterValuation T O) {a c c' : L} (hc : c ∈ matrix_submodule (analytic_jet_coordinates T)) (hc' : c' ∈ matrix_submodule (analytic_jet_coordinates T)) (l : O.valuation (a - c) < 1)
    (l' : O.valuation (a - c') < 1) : c = c' := by
  by_contra hn
  have := O.valuation.map_sub_lt l' l
  rw [sub_sub_sub_cancel_left, h.one _ (sub_mem hc hc') (sub_ne_zero.2 hn)] at this
  exact lt_irrefl _ this
theorem jet_submodule_le (T : Fin (n + 1) → L) : matrix_submodule (analytic_jet_coordinates T) ≤ matrix_submodule T :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)

def com_109 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
theorem specialize_first_variable_zero : com_109 n (MvPolynomial.X 0) = 0 := by simp [com_109]
theorem specialize_successor_variable (i : Fin n) : com_109 n (MvPolynomial.X i.succ) = MvPolynomial.X i := by simp [com_109]
theorem first_variable_dvd_sub_specialization (J : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.X 0 ∣ J - MvPolynomial.rename Fin.succ (com_109 n J) := by
  induction J using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [specialize_first_variable_zero]
    · rw [map_mul, specialize_successor_variable, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact hp.mul_right _
theorem specialize_rename_succ (F : MvPolynomial (Fin n) ℤ) : com_109 n (MvPolynomial.rename Fin.succ F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, specialize_successor_variable]
theorem factor_ne_zero_of_variable_not_dvd {J : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ J) : com_109 n J ≠ 0 := fun e =>
  h (by simpa [e] using first_variable_dvd_sub_specialization J)
theorem eval_jet_eq_eval_rename (F : MvPolynomial (Fin n) ℤ) : eval_int_mv_polynomial (analytic_jet_coordinates T) F = eval_int_mv_polynomial T (MvPolynomial.rename Fin.succ F) := by
  rw [eval_int_eq_aeval, eval_int_eq_aeval, MvPolynomial.aeval_rename]; rfl
theorem jet_coordinates_independent (h : AlgebraicIndependent ℚ T) : AlgebraicIndependent ℚ (analytic_jet_coordinates T) := h.comp _ (Fin.succ_injective n)

theorem Over.residue_factors_through_zmod (h : AlgebraicIndependent ℚ T) (hO : Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O) : SmallParameterValuation T O := by
  have u : ∀ F, F ≠ 0 → O.valuation (eval_int_mv_polynomial (analytic_jet_coordinates T) F) = 1 := fun F hF => by
    rw [eval_jet_eq_eval_rename]
    refine hO.exists_adjoin_coeffs_of_valuation_cover fun d => hF ?_
    have := map_dvd (com_109 n) d
    rwa [specialize_first_variable_zero, specialize_rename_succ, zero_dvd_iff] at this
  refine ⟨h.ne_zero 0, (independent_coordinate_valuation h hO).lt, fun c hc h0 => ?_⟩
  have hF := fraction_field_image_of_independent (jet_coordinates_independent h)
  obtain ⟨x, y, hy, e⟩ := hF.exists_valuation_extension_adjoin ⟨c, hc⟩
  have hx : x ≠ 0 := by rintro rfl; exact mul_ne_zero h0 (hF.eval_ne_zero_iff_eventually hy) (e.trans (map_zero _))
  have := congrArg O.valuation e
  rwa [map_mul, u x hx, u y hy, mul_one] at this
theorem Over.submodule_bound_of_compatible_valuations (hO : Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    O.valuation (eval_int_mv_polynomial T J - eval_int_mv_polynomial (analytic_jet_coordinates T) (com_109 n J)) < 1 := by
  rw [eval_jet_eq_eval_rename, ← map_sub]; exact (hO _).2.2 (first_variable_dvd_sub_specialization J)

abbrev eval_ring_hom (j : P →+* L) (s : L) : P[X] →+* L := eval₂RingHom j s
variable {j : P →+* L} {s : L}
theorem eval_ring_hom_variable : eval_ring_hom j s X = s := eval₂_X _ _
theorem eval_ring_hom_constant (x : P) : eval_ring_hom j s (C x) = j x := eval₂_C _ _
theorem eval_ring_hom_mem {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h : ∀ x, j x ∈ A) (hs : s ∈ A) (x : P[X]) :
    eval_ring_hom j s x ∈ A := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a => rw [coe_eval₂RingHom, eval₂_monomial]; exact mul_mem (h a) (pow_mem hs m)
theorem IsFractionFieldImage.k (hκ : IsFractionFieldImage (matrix_submodule (analytic_jet_coordinates T)) j) (x : P) : j x ∈ matrix_submodule (analytic_jet_coordinates T) := by
  obtain ⟨b, hb⟩ := hκ.mem x; rw [hb]; exact b.2

theorem SmallParameterValuation.over (h : SmallParameterValuation T O) (hκ : IsFractionFieldImage (matrix_submodule (analytic_jet_coordinates T)) j) (hs : O.valuation s < 1) : Over (eval_ring_hom j s) X O := by
  have m := eval_ring_hom_mem O (fun x => h.pow_mul_mem_of_span_mul_le (hκ.k x)) ((O.valuation_le_one_iff _).1 hs.le)
  have l : ∀ x, O.valuation (eval_ring_hom j s (X * x)) < 1 := fun x => by
    rw [map_mul, map_mul, eval_ring_hom_variable]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m x))) hs
  refine fun x => ⟨m x, fun hx => ?_, by rintro ⟨y, rfl⟩; exact l y⟩
  obtain ⟨y, hy⟩ := X_dvd_sub_C (p := x)
  have := l y
  rw [← hy, map_sub, eval_ring_hom_constant] at this
  exact X_dvd_iff.2 (hκ.inj ((h.eq (hκ.k _) (zero_mem _) this (by rwa [sub_zero])).trans (map_zero j).symm))

variable [IsDomain P] [UniqueFactorizationMonoid P]

theorem SmallParameterValuation.exists_valuation_extension_adjoin (h : SmallParameterValuation T O) (hκ : IsFractionFieldImage (matrix_submodule (analytic_jet_coordinates T)) j) (hs : O.valuation s < 1) (hK : s ∈ matrix_submodule T) {c : P}
    (hc : T 0 = j c * s) : IsFractionFieldImage (matrix_submodule T) (eval_ring_hom j s) := by
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hc, mul_zero])
  have m : ∀ x, eval_ring_hom j s x ∈ Subfield.closure (Set.range (eval_ring_hom j s)) := fun x => Subfield.subset_closure ⟨x, rfl⟩
  refine fraction_field_image_of_mem_closure ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (eval_ring_hom_mem _ (fun x => jet_submodule_le T (hκ.k x)) hK)
    (Fin.cases ?_ fun i => ?_)
  · by_contra h0
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor h0 prime_X.irreducible
    rw [map_mul, map_pow, eval_ring_hom_variable] at hx
    have := (h.over hκ hs).exists_adjoin_coeffs_of_valuation_cover ha
    rw [(mul_eq_zero.1 hx).resolve_left (pow_ne_zero k s0), map_zero] at this
    exact zero_ne_one this
  · have := m (C c * X)
    rwa [map_mul, eval_ring_hom_constant, eval_ring_hom_variable, ← hc] at this
  · obtain ⟨x, y, hy, e⟩ := hκ.exists_valuation_extension_adjoin ⟨_, mem_matrix_submodule (analytic_jet_coordinates T) i⟩
    have := div_mem (m (C x)) (m (C y))
    rwa [eval_ring_hom_constant, eval_ring_hom_constant, ← e, mul_div_cancel_right₀ _ (hκ.eval_ne_zero_iff_eventually hy)] at this

theorem SmallParameterValuation.exists_jet_approximation (h : SmallParameterValuation T O) (hκ : IsFractionFieldImage (matrix_submodule (analytic_jet_coordinates T)) j) (b : matrix_submodule T) (hb : (b : L) ∈ O) :
    ∃ c ∈ matrix_submodule (analytic_jet_coordinates T), O.valuation (b - c) < 1 := by
  have hO := h.over hκ h.lt
  obtain ⟨x, y, -, e, hr⟩ := (h.exists_valuation_extension_adjoin hκ h.lt (mem_matrix_submodule T 0) (c := 1) (by simp)).dist_le_of_rare_residue_error b
  have frame_residual : j (y.coeff 0) ≠ 0 := hκ.eval_ne_zero_iff_eventually fun e => hr X O prime_X hO hb (X_dvd_iff.2 e)
  have hx := (hO _).2.2 (X_dvd_sub_C (p := x))
  have hy := (hO _).2.2 (X_dvd_sub_C (p := y))
  rw [map_sub, eval_ring_hom_constant] at hx hy
  refine ⟨_, div_mem (hκ.k (x.coeff 0)) (hκ.k (y.coeff 0)), ?_⟩
  have e' : (b : L) - j (x.coeff 0) / j (y.coeff 0) =
      (eval_ring_hom j (T 0) x - j (x.coeff 0) - b * (eval_ring_hom j (T 0) y - j (y.coeff 0))) / j (y.coeff 0) := by
    rw [← e]; change _ = ((b : L) * _ - _ - _) / _; field_simp; ring
  rw [e', map_div₀, h.one _ (hκ.k _) frame_residual, div_one]
  refine O.valuation.map_sub_lt hx ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) hy

theorem residue_mul_eq_zero_of_gap_relations (a : O) : IsLocalRing.residue O a = 0 ↔ O.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

theorem SmallParameterValuation.exists_preimage_of_close_integral (h : SmallParameterValuation T O) (hκ : IsFractionFieldImage (matrix_submodule (analytic_jet_coordinates T)) j) (hs : O.valuation s < 1) {b c : L}
    (hb : (eval_ring_hom j s).IsIntegralElem b) (hc : c ∈ matrix_submodule (analytic_jet_coordinates T)) (l : O.valuation (b - c) < 1) : ∃ r, j r = c := by
  have hO := h.over hκ hs
  have unit_subspace : b ∈ O := (is_integral_adjoin_iff_monic_eval_eq_zero _).1 hb O fun x => (hO x).1
  let ρ := IsLocalRing.residue O
  let j' : P[X] →+* O := (eval_ring_hom j s).codRestrict O fun x => (hO x).1
  let ι : matrix_submodule (analytic_jet_coordinates T) →+* O := (algebraMap (matrix_submodule (analytic_jet_coordinates T)) L).codRestrict O fun x => h.pow_mul_mem_of_span_mul_le x.2
  let jacobian_matrix_identity : P →+* matrix_submodule (analytic_jet_coordinates T) := j.codRestrict _ hκ.k
  have e : ρ.comp j' = (ρ.comp ι).comp (jacobian_matrix_identity.comp constantCoeff) := RingHom.ext fun x => by
    change ρ (j' x) = ρ (ι (jacobian_matrix_identity (x.coeff 0)))
    rw [← sub_eq_zero, ← map_sub, residue_mul_eq_zero_of_gap_relations]
    have := (hO _).2.2 (X_dvd_sub_C (p := x))
    rwa [map_sub, eval_ring_hom_constant] at this
  obtain ⟨Q, hQ, h0⟩ := hb
  have h1 : Q.eval₂ j' ⟨b, unit_subspace⟩ = 0 := Subtype.ext ((hom_eval₂ Q j' O.subtype _).trans h0)
  have h2 : ρ ⟨b, unit_subspace⟩ = (ρ.comp ι) ⟨c, hc⟩ := by
    change _ = ρ (ι _); rw [← sub_eq_zero, ← map_sub, residue_mul_eq_zero_of_gap_relations]; exact l
  have h3 := hom_eval₂ Q j' ρ ⟨b, unit_subspace⟩
  rw [h1, map_zero, e, h2, ← hom_eval₂] at h3
  have h4 := (map_eq_zero _).1 h3.symm
  refine hκ.mem_of_integral_over_adjoin (b := ⟨c, hc⟩) ⟨Q.map constantCoeff, hQ.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ Q (jacobian_matrix_identity.comp constantCoeff) (algebraMap (matrix_submodule (analytic_jet_coordinates T)) L) _).symm.trans (by rw [h4, map_zero])

theorem SmallParameterValuation.scaled_span_pow_mul_mem (ext : intermediate_field_matrix_condition_4) (h : SmallParameterValuation T O) (hT : AlgebraicIndependent ℚ T) {a : L} {D : ℕ} {B : ℝ} (ha : finite_place_sum T a D B)
    {F : MvPolynomial (Fin n) ℤ} (l : O.valuation (a - eval_int_mv_polynomial (analytic_jet_coordinates T) F) < 1) : ClosedProjectiveEmbedding F D B := by
  intro t r h1 h2
  have hκ := fraction_field_image_eval (y := analytic_jet_coordinates T) (jet_coordinates_independent hT) fun _ => .inl rfl
  have hO := h.over hκ h.lt
  have hi : ∀ b ∈ divisor_section_space_1 T, (eval_ring_hom (rational_polynomial_eval (analytic_jet_coordinates T)) (T 0)).IsIntegralElem b := fun b hb => (is_integral_adjoin_iff_monic_eval_eq_zero _).2 fun V hV =>
    mem_iff_forall_valuation_subrings.1 hb V (Fin.cases (by simpa using hV X) fun i => by simpa using hV (C (MvPolynomial.X i)))
      fun q => by simpa using hV (C (MvPolynomial.C q))
  let ρ : divisor_section_space_1 T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    ((divisor_section_space_1 T).subtype.codRestrict O fun b => (is_integral_adjoin_iff_monic_eval_eq_zero _).1 (hi b b.2) O fun x => (hO x).1)
  have hρ : ∀ b : divisor_section_space_1 T, ρ.rangeRestrict b = 0 ↔ O.valuation (b : L) < 1 := fun b =>
    Subtype.ext_iff.trans (residue_mul_eq_zero_of_gap_relations _)
  let automorphy_factor_ne_zero_of_iso : (MvPolynomial (Fin n) ℚ)[X] →+* divisor_section_space_1 T := (eval_ring_hom (rational_polynomial_eval (analytic_jet_coordinates T)) (T 0)).codRestrict _
    (eval_ring_hom_mem _ (rational_eval_mem _ (fun i => coordinate_mem_generated T _) (rat_cast_mem T)) (coordinate_mem_generated T 0))
  obtain ⟨ψ, hψ⟩ := ext _ _ ℂ (ρ.rangeRestrict.comp automorphy_factor_ne_zero_of_iso) ((rational_polynomial_eval t).comp constantCoeff)
    (RingHom.IsIntegral.trans _ _ (fun b => by
      obtain ⟨Q, hQ, h0⟩ := hi b b.2
      exact ⟨Q, hQ, Subtype.ext ((hom_eval₂ Q automorphy_factor_ne_zero_of_iso (divisor_section_space_1 T).subtype _).trans h0)⟩)
      (RingHom.isIntegral_of_surjective _ ρ.rangeRestrict_surjective)) fun x hx => by
        have := X_dvd_iff.1 ((hO x).2.1 ((hρ (automorphy_factor_ne_zero_of_iso x)).1 hx))
        change rational_polynomial_eval t (x.coeff 0) = 0
        rw [this, map_zero]
  have v1 : ∀ x, val (ψ.comp ρ.rangeRestrict) (eval_ring_hom (rational_polynomial_eval (analytic_jet_coordinates T)) (T 0) x) = rational_polynomial_eval t (x.coeff 0) := fun x =>
    (val_eq_hom _ (automorphy_factor_ne_zero_of_iso x)).trans (RingHom.congr_fun hψ x)
  have v2 : ∀ i, val (ψ.comp ρ.rangeRestrict) (analytic_jet_coordinates T i) = t i := fun i => by simpa using v1 (C (MvPolynomial.X i))
  have v3 : val (ψ.comp ρ.rangeRestrict) (T 0) = 0 := by simpa using v1 X
  have := ha.2 (ψ.comp ρ.rangeRestrict) r h1 (Fin.cases (by rw [v3, norm_zero]; linarith) fun i => (v2 i).symm ▸ h2 i)
  have m : eval_int_mv_polynomial (analytic_jet_coordinates T) F ∈ divisor_section_space_1 T := aeval_mem_of_integral_coeffs _ (fun i => coordinate_mem_generated T _) F
  have e := val_sub_1 (ψ.comp ρ.rangeRestrict) ha.matrix_relation_of_mem m
  rw [val_of_cross_mul _ (sub_mem ha.matrix_relation_of_mem m), RingHom.comp_apply, (hρ _).2 l, map_zero, eq_comm, sub_eq_zero, eval_int_eq_aeval,
    place_aeval _ fun i => coordinate_mem_generated T _] at e
  simp only [v2] at e
  rwa [e] at this

variable (δ : Derivation ℤ L L)

theorem derivation_rat (q : ℚ) : δ q = 0 := by
  rw [Rat.cast_def, δ.leibniz_div, δ.map_intCast, δ.map_natCast]; simp
theorem derivation_vanishes_on_jet_span (h : ∀ i, i ≠ 0 → δ (T i) = 0) {c : L} (hc : c ∈ matrix_submodule (analytic_jet_coordinates T)) : δ c = 0 := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ i.succ_ne_zero
  | algebraMap x => exact derivation_rat δ x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [δ.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem derivation_eval_eq_euler (h : ∀ x, δ (j x) = 0) (hs : δ s = s) (x : P[X]) : δ (eval_ring_hom j s x) = eval_ring_hom j s (X * derivative x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial m a =>
    rw [derivative_monomial, map_mul, eval_ring_hom_variable, coe_eval₂RingHom, eval₂_monomial, eval₂_monomial, δ.leibniz, h,
      δ.leibniz_pow, hs, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

variable [IsAlgClosed L] [Algebra.IsAlgebraic (matrix_submodule T) L]

theorem mem_comap_of_mem_fixed {V : ValuationSubring L} (g : L ≃ₐ[matrix_submodule T] L) {a : L} (ha : a ∈ matrix_submodule T) (h : a ∈ V) :
    a ∈ V.comap (g : L →+* L) := ValuationSubring.mem_comap.2 (by
  have : g a = a := g.commutes ⟨a, ha⟩
  rwa [RingHom.coe_coe, this])

theorem SmallParameterValuation.coordinate_pow_mem_of_homogeneous_system (h : SmallParameterValuation T O) (hκ : IsFractionFieldImage (matrix_submodule (analytic_jet_coordinates T)) j) (hQ : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P))
    (d0 : δ (T 0) = T 0) (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w w₀ f c : L} (hw : w ∈ matrix_submodule T) (hw₀ : w₀ ∈ matrix_submodule (analytic_jet_coordinates T))
    (wei_121 : w₀ ≠ 0) (hww : O.valuation (w - w₀) < 1)
    (hwI : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → w ∈ V)
    (hf : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → f ∈ V) (Λ : Finset (ℕ × ℕ)) (k : ℕ)
    (hD : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → (T 0 * w)⁻¹ ∈ V → block_diagonal_sum δ Λ f ∈ V)
    (hO : ∀ g : L ≃ₐ[matrix_submodule T] L, O.valuation (g (block_diagonal_sum δ Λ f)) ≤ O.valuation (T 0) ^ k)
    {ι : Type} (B : Finset ι) (g : ι → L ≃ₐ[matrix_submodule T] L) (hc : c ∈ matrix_submodule (analytic_jet_coordinates T))
    (l : O.valuation (∑ i ∈ B, g i (block_diagonal_sum δ Λ f) / T 0 ^ k - c) < 1) : ∃ r, j r = w₀ ^ k * c := by
  obtain ⟨J, blo_104⟩ := (h.exists_valuation_extension_adjoin hκ h.lt (mem_matrix_submodule T 0) (c := 1) (by simp)).mem_of_integral_over_adjoin (b := ⟨w, hw⟩)
    ((is_integral_adjoin_iff_monic_eval_eq_zero _).2 fun V hV => hwI V (fun x => by simpa using hV (C x)) (by simpa using hV X))
  change _ = w at blo_104
  have e0 : j (J.coeff 0) = w₀ := h.eq (hκ.k _) hw₀ (by
    have := ((h.over hκ h.lt) _).2.2 (X_dvd_sub_C (p := J))
    rwa [map_sub, eval_ring_hom_constant, blo_104] at this) hww
  set c₀ := J.coeff 0
  have u0 := h.one _ hw₀ wei_121
  obtain ⟨s, hs⟩ : ∃ s, T 0 = w₀ * s := ⟨T 0 / w₀, by field_simp⟩
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hs, mul_zero])
  have extend_matrix_subspace : s ∈ matrix_submodule T := by
    have := div_mem (mem_matrix_submodule T 0) (jet_submodule_le T hw₀)
    rwa [hs, mul_div_cancel_left₀ _ wei_121] at this
  have abs_sum_le_of_forall_le : O.valuation s = O.valuation (T 0) := by rw [hs, map_mul, u0, one_mul]
  have derivative_transformed_section : δ s = s := by
    rw [hs, δ.leibniz, derivation_vanishes_on_jet_span δ d1 hw₀, smul_zero, add_zero, smul_eq_mul] at d0
    exact mul_left_cancel₀ wei_121 d0
  have separating_coordinates_smul := abs_sum_le_of_forall_le.trans_lt h.lt
  have hF := h.exists_valuation_extension_adjoin hκ separating_coordinates_smul extend_matrix_subspace (c := c₀) (by rw [e0, hs])
  have hX := h.over hκ separating_coordinates_smul
  have analytic_comparison_of_trace := derivation_eval_eq_euler δ (fun x => derivation_vanishes_on_jet_span δ d1 (hκ.k x)) derivative_transformed_section
  have hK := hF.aev_100 δ fun x => ⟨_, analytic_comparison_of_trace x⟩
  have map_zeta_ratio_inv_action : eval_ring_hom j s (C c₀ * X) = T 0 := by rw [map_mul, eval_ring_hom_constant, eval_ring_hom_variable, e0, hs]
  set GradedVanishingFiltration : P[X] := 1 + X * J.divX.comp (C c₀ * X) with hJt
  have weighted_idempotent_presentation : w = w₀ * eval_ring_hom j s GradedVanishingFiltration := by
    have : eval_ring_hom j s (J.divX.comp (C c₀ * X)) = eval_ring_hom j (T 0) J.divX := by rw [← map_zeta_ratio_inv_action]; exact eval₂_comp _
    rw [hJt, map_add, map_mul, this, map_one, eval_ring_hom_variable, ← blo_104]
    conv_lhs => rw [← divX_mul_X_add J, map_add, map_mul, eval_ring_hom_variable, eval_ring_hom_constant, e0]
    linear_combination eval_ring_hom j (T 0) J.divX * hs
  have hQ' : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P[X]) := fun m hm => by simpa using (hQ m hm).map (C (R := P))
  have h_ne_zero_875 : GradedVanishingFiltration ≠ 0 := fun e => by simpa [hJt] using congrArg (coeff · 0) e
  have mem_valuation_subring_away_from_divisors : ∀ g : L ≃ₐ[matrix_submodule T] L, g (block_diagonal_sum δ Λ f) / s ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow, abs_sum_le_of_forall_le]; exact div_le_one_of_le₀ (hO g) zero_le
  obtain ⟨m, hm⟩ := hF.clear hQ' (a := ∑ i ∈ B, g i (block_diagonal_sum δ Λ f) / s ^ k) h_ne_zero_875 fun π hπ lift_residue_coordinates_2 => by
    suffices ∃ V, Over (eval_ring_hom j s) π V ∧ ∀ g : L ≃ₐ[matrix_submodule T] L, g (block_diagonal_sum δ Λ f) / s ^ k ∈ V by
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨V, h1, fun g' => ?_⟩
      have : g' s = s := g'.commutes ⟨s, extend_matrix_subspace⟩
      simp only [map_sum, map_div₀, map_pow, this]
      exact sum_mem fun i _ => h2 (g' * g i)
    by_cases dX : π ∣ X
    · exact ⟨O, hX.indep_pair_reassoc prime_X hπ dX, mem_valuation_subring_away_from_divisors⟩
    obtain ⟨V, hV⟩ := absolute_value_valuation_compatibility_holds _ L (eval_ring_hom j s) π hF.inj hπ
    refine ⟨V, hV, fun g => mem_atlas_of_linear_generators (w := s ^ k) (by
      have := hV.exists_adjoin_coeffs_of_valuation_cover dX
      rw [eval_ring_hom_variable] at this; rw [map_pow, this, one_pow]) ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k s0)]
    have m1 : ∀ x, j x ∈ V.comap (g : L →+* L) := fun x => mem_comap_of_mem_fixed g (jet_submodule_le T (hκ.k x)) (by simpa using (hV (C x)).1)
    have dot_product_singleton_words : T 0 ∈ V.comap (g : L →+* L) := mem_comap_of_mem_fixed g (mem_matrix_submodule T 0) (map_zeta_ratio_inv_action ▸ (hV _).1)
    by_cases bounded_relation_complexity_of_projection : π ∣ C c₀
    · obtain ⟨q, hq⟩ := hF.mem π
      have c0 : c₀ ≠ 0 := fun e => wei_121 (by rw [← e0, e, map_zero])
      have hd : π.natDegree = 0 := by simpa using natDegree_le_of_dvd bounded_relation_complexity_of_projection (C_ne_zero.2 c0)
      have ld := (hV.scaled_ball_mean_le_integral hF hπ (fun m hm d => hπ.not_isUnit (isUnit_of_dvd_unit d (hQ' m hm))) hq).algebraic_dependence_over_tower δ
        (hV.log_abs_eq_neg_weight_mul_ord hF hπ δ (fun x => analytic_comparison_of_trace x ▸ (hV _).1) (by rw [analytic_comparison_of_trace, derivative_of_natDegree_zero hd]; simp))
      rw [← block_diagonal_sum_commutes_with_map δ g (derivation_commutes_with_aut δ hK g), ← V.valuation_le_one_iff]
      exact (valuation_block_diagonal_sum_le δ ld Λ _).trans ((V.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hf _ m1 dot_product_singleton_words)))
    · refine ValuationSubring.mem_comap.1 (hD _ m1 dot_product_singleton_words (mem_comap_of_mem_fixed g (inv_mem (mul_mem (mem_matrix_submodule T 0) hw)) ?_))
      have u1 := hV.exists_adjoin_coeffs_of_valuation_cover bounded_relation_complexity_of_projection
      have mem_subfield_of_algebraic_sequence := hV.exists_adjoin_coeffs_of_valuation_cover dX
      rw [eval_ring_hom_constant, e0] at u1; rw [eval_ring_hom_variable] at mem_subfield_of_algebraic_sequence
      rw [← V.valuation_le_one_iff, map_inv₀, weighted_idempotent_presentation, hs, map_mul, map_mul, map_mul, u1, mem_subfield_of_algebraic_sequence, hV.exists_adjoin_coeffs_of_valuation_cover lift_residue_coordinates_2]; simp
  refine h.exists_preimage_of_close_integral hκ separating_coordinates_smul hm (mul_mem (pow_mem hw₀ k) hc) ?_
  have distinguished_submodule : ∑ i ∈ B, g i (block_diagonal_sum δ Λ f) / s ^ k ∈ O := sum_mem fun i _ => mem_valuation_subring_away_from_divisors _
  have complex_linear_part_basis : ∑ i ∈ B, g i (block_diagonal_sum δ Λ f) / s ^ k = w₀ ^ k * ∑ i ∈ B, g i (block_diagonal_sum δ Λ f) / T 0 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow]; field_simp
  have l1 := (hX _).2.2 ((show X ∣ GradedVanishingFiltration - 1 from ⟨_, add_sub_cancel_left _ _⟩).trans (sub_one_dvd_pow_sub_one GradedVanishingFiltration m))
  rw [map_sub, map_pow, map_one] at l1
  set a := ∑ i ∈ B, g i (block_diagonal_sum δ Λ f) / s ^ k
  have e : eval_ring_hom j s GradedVanishingFiltration ^ m * a - w₀ ^ k * c = (eval_ring_hom j s GradedVanishingFiltration ^ m - 1) * a + w₀ ^ k * (∑ i ∈ B, g i (block_diagonal_sum δ Λ f) / T 0 ^ k - c) := by
    linear_combination complex_linear_part_basis
  rw [e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 distinguished_submodule)) l1
  · rwa [map_pow, u0, one_pow, one_mul]

end SiegelGeometry.scalar_extension_condition_1
