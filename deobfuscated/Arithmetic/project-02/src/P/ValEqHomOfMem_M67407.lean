import P.ModelLiftingPrinciples_M30599
import P.TorusApproximationOfLinearMaps_M81413

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Cone DenseRationalPlaceSystem Genus_1 w_arith.Hyperbolic_1

section Points
variable {K : Type} [Field K] [CharZero K]

private abbrev torus_evaluation {R : Subalgebra ℚ K} (φ : TorusCoordinateRealization R) : R →ₐ[ℚ] ℂ := φ

private def exists_algebraically_closed_lift {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : TorusCoordinateRealization R') : R →+* ℂ :=
  ((torus_evaluation φ).comp (Subalgebra.inclusion hle)).toRingHom

private lemma val_eq_hom_of_mem {R : Subalgebra ℚ K} (φ : TorusCoordinateRealization R) {a : K} (h : a ∈ R) : φ.val a = torus_evaluation φ ⟨a, h⟩ := by
  simp only [TorusCoordinateRealization.val, h, ↓reduceDIte]

private lemma root_weight_apply {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : TorusCoordinateRealization R') (a : R) :
    exists_algebraically_closed_lift hle φ a = φ.val (a : K) := by
  rw [val_eq_hom_of_mem φ (hle a.2)]
  rfl

private lemma specialization_bound_of_alg_size {R : Subalgebra ℚ K} (φ : TorusCoordinateRealization R) {a : K} (ha : a ≠ 0) (hR : a ∈ R) (hR' : a⁻¹ ∈ R) :
    φ.val a ≠ 0 := by
  intro h0
  have e : (⟨a, hR⟩ : R) * ⟨a⁻¹, hR'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha)
  have := congrArg (torus_evaluation φ) e
  rw [map_mul, map_one, ← val_eq_hom_of_mem φ hR, h0, zero_mul] at this
  exact zero_ne_one this

private lemma val_aeval_div {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ : TorusCoordinateRealization R) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      MvPolynomial.aeval (fun p => φ.val (x p)) r / MvPolynomial.aeval (fun p => φ.val (x p)) s := by
  let y : Fin N → R := fun p => ⟨x p, hx p⟩
  have hφ : (fun p => φ.val (x p)) = fun p => torus_evaluation φ (y p) := funext fun p => val_eq_hom_of_mem φ (hx p)
  have com_102 : ∀ t : MvPolynomial (Fin N) ℚ, MvPolynomial.aeval x t = (MvPolynomial.aeval y t : K) := fun t => by
    rw [show (MvPolynomial.aeval y t : K) = R.val (MvPolynomial.aeval y t) from rfl, MvPolynomial.comp_aeval_apply]
    rfl
  rw [hφ, ← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [com_102 s] at hs
  have hmem : (MvPolynomial.aeval x r) * (MvPolynomial.aeval x s)⁻¹ ∈ R := by
    rw [com_102, com_102]; exact R.mul_mem (MvPolynomial.aeval y r).2 hs
  rw [val_eq_hom_of_mem φ hmem]
  have e : (⟨_, hmem⟩ : R) = MvPolynomial.aeval y r * ⟨_, hs⟩ := Subtype.ext (by simp [com_102])
  rw [e, map_mul]
  congr 1
  by_cases h0 : (MvPolynomial.aeval y s : K) = 0
  · have h1 : MvPolynomial.aeval y s = 0 := Subtype.ext h0
    have h2 : (⟨_, hs⟩ : R) = 0 := Subtype.ext (by simp [h0])
    rw [h2, h1, map_zero, inv_zero]
  · have e' : MvPolynomial.aeval y s * ⟨_, hs⟩ = 1 := Subtype.ext (by simp [h0])
    have := congrArg (torus_evaluation φ) e'
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this

private lemma torus_eval_eq_of_agree {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ φ' : TorusCoordinateRealization R)
    (h : ∀ p, φ.val (x p) = φ'.val (x p)) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      φ'.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) := by
  rw [val_aeval_div x hx r s hs, val_aeval_div x hx r s hs, funext h]

end Points

private lemma countable_of_fg_subalgebra {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (h : R.FG) : Countable R := by
  obtain ⟨G, rfl⟩ := h
  rw [Algebra.adjoin_eq_range]
  exact Set.Countable.to_subtype (Set.countable_range (MvPolynomial.aeval Subtype.val))

private lemma effective_form_mono {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {β β' : X → ℝ} (h : U.EffectiveForm_1 β)
    (hle : U.Le β β') : U.EffectiveForm_1 β' := by
  obtain ⟨k, hk, f, ⟨h_loc_23680, house_zero_2, C, hC⟩, hf⟩ := h
  obtain ⟨B, hB⟩ := hle
  refine ⟨k, hk, f, ⟨h_loc_23680, house_zero_2, max C 0 * Real.exp (k * B), fun x hx => ?_⟩, hf⟩
  have h1 : ((k : ℝ) • β) x ≤ k * B + ((k : ℝ) • β') x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hB x hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (((k : ℝ) • β) x) := hC x hx
    _ ≤ max C 0 * Real.exp (((k : ℝ) • β) x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (k * B + ((k : ℝ) • β') x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (le_max_right _ _)
    _ = max C 0 * Real.exp (k * B) * Real.exp (((k : ℝ) • β') x) := by rw [Real.exp_add, mul_assoc]

private lemma trace_constant_pos {Q : System} (hQ : Q.EquivariantRadialContraction) (c : ℕ) : 0 < Q.hom_congruence_of_trace_nondegenerate c :=
  Nat.mul_pos hQ.weights.1 (Nat.factorial_pos _)

private lemma small_scalar_is_unit {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K) (g : ℕ) : IsUnit (small g : R) := by
  have h0 : (small g : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · simpa using R.algebraMap_mem ((small g : ℚ)⁻¹)
  · simp [h0]


private lemma coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : CyclicInvariantDivisor R g n) (ρ : R →+* R')
    (q : sta_100 n) : (M.map ρ).eval2_pderiv_sum_smul_map q = ρ (M.eval2_pderiv_sum_smul_map q) := by
  rcases q with q | q <;> rfl

private lemma is_form_map (exists_bihomogeneous_coordinates : pairing_absolute_value_hypothesis) {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} {M : CyclicInvariantDivisor R g n}
    {S : Finset ℕ} (hg : 0 < g) (h : M.IsForm_1 S) (ρ : R →+* R') : (M.map ρ).IsForm_1 S := by
  refine ⟨⟨BaseChange.normalized_gap_basis_map ρ h.1.1, fun j w hw => ?_, BaseChange.related_matrix_images_map ρ h.1.2.2.1, h.1.2.2.2⟩,
    ((exists_bihomogeneous_coordinates R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩
  show ρ (M.c j w) = 0
  rw [h.1.2.1 j w hw, map_zero]

private lemma weighted_monomial_pairing_bound (exists_bihomogeneous_coordinates : pairing_absolute_value_hypothesis) (table : SignedPairingIdentities) {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → sta_100 n}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : Isw_100 g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.DifferentialGenericPoint x) (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (hx' : ∀ p, (x' p : K) = x p) :
    ∃ M : CyclicInvariantDivisor R g n, M.IsForm_1 S₀ ∧ M.eval2_pderiv_sum_smul_map ∘ co = x' := by
  obtain ⟨M, hM, h_le_69⟩ := (hD.point K x).1 hx.1
  have hu : IsUnit (small g : R.toSubring) := by
    obtain ⟨⟨a, b, hab, hba⟩, ha⟩ := small_scalar_is_unit R g
    exact ⟨⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, Subtype.ext (congrArg Subtype.val hab),
      Subtype.ext (congrArg Subtype.val hba)⟩, Subtype.ext (congrArg Subtype.val ha)⟩
  obtain ⟨M₀, h_loc_3537, is_unit_of_matrix_base_change⟩ := ((table g n S₀ Q co cell hg hD K).1 M hM).2.1 R.toSubring hu
    fun p => by rw [show M.eval2_pderiv_sum_smul_map (co p) = (M.eval2_pderiv_sum_smul_map ∘ co) p from rfl, h_le_69, ← hx' p]; exact (x' p).2
  let e : R.toSubring →+* R :=
    { toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨M₀.map e, ?_, funext fun p => Subtype.ext ?_⟩
  · exact is_form_map exists_bihomogeneous_coordinates hg h_loc_3537 e
  · have := congrArg (fun E : CyclicInvariantDivisor K g n => E.eval2_pderiv_sum_smul_map (co p)) is_unit_of_matrix_base_change
    simp only [coordinate_factor_map] at this
    rw [show M.eval2_pderiv_sum_smul_map (co p) = (M.eval2_pderiv_sum_smul_map ∘ co) p from rfl, h_le_69, ← hx' p] at this
    rw [Function.comp_apply, coordinate_factor_map]
    exact this

section exists_clopen_chart_over_subalgebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {R : Subalgebra ℚ K} {U : BoundaryClosedFlags (TorusCoordinateRealization R) n} {ξ : Fin n → K}
  {D : Fin n → Derivation ℚ K K}

private lemma radical_bound_pos_of_unit (φ : TorusCoordinateRealization R) {len : ℕ} (v : Fin len → K) (wed_100 : ∀ l, v l ∈ R ∧ (v l)⁻¹ ∈ R)
    (eva_108 : ∃ l, v l ≠ 0) : 0 < exists_bounded_radical_certificate (φ.exi_110 v) := by
  obtain ⟨l, hl⟩ := eva_108
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (specialization_bound_of_alg_size φ hl (wed_100 l).1 (wed_100 l).2)) 2⟩

private lemma separated_basis_data_of_nonzero_row (hU : ClopenCoordinateChart U ξ D) (P : weighted_sum_condition K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (eva_108 : ∀ i, ∃ l, P.w i l ≠ 0) (i : Fin 5) : U.SeparatedBasisData (P.exists_embedding_transcendental_image i) :=
  ⟨P.len, fun l => TorusCoordinateRealization.val (P.w i l), fun l => hU.germ_control_of_bounded_norm _ (hw i l).1,
    fun φ _ => ⟨radical_bound_pos_of_unit φ (P.w i) (hw i) (eva_108 i), rfl⟩⟩

private lemma theta_nonneg_of_dominates (hU : ClopenCoordinateChart U ξ D) (P : weighted_sum_condition K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (eva_108 : ∀ i, ∃ l, P.w i l ≠ 0) (hdom : ∀ l, Dominates_1 ℚ (P.w 2) (P.w 3 l)) : U.Le 0 P.θ := by
  choose B hB using fun l => hU.absolute_value_extension_estimate (Fin P.len) (P.w 2) (P.w 3 l) (fun j => (hw 2 j).1) (hw 3 l).1 (hdom l)
  refine ⟨|Real.log (∑ l, B l)|, fun φ _ => ?_⟩
  have h2 := radical_bound_pos_of_unit φ (P.w 2) (hw 2) (eva_108 2)
  have h3 := radical_bound_pos_of_unit φ (P.w 3) (hw 3) (eva_108 3)
  have hle : exists_bounded_radical_certificate (φ.exi_110 (P.w 3)) ≤ (∑ l, B l) * exists_bounded_radical_certificate (φ.exi_110 (P.w 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hB l φ
  have hS : 0 < ∑ l, B l := pos_of_mul_pos_left (h3.trans_le hle) h2.le
  have := Real.log_le_log h3 hle
  rw [Real.log_mul hS.ne' h2.ne'] at this
  simp only [Pi.zero_apply, weighted_sum_condition.θ, Pi.sub_apply, weighted_sum_condition.exists_embedding_transcendental_image]
  linarith [le_abs_self (Real.log (∑ l, B l))]

end exists_clopen_chart_over_subalgebra

private lemma place_val_zero {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : TorusCoordinateRealization R) : φ.val (0 : K) = 0 := by
  unfold TorusCoordinateRealization.val
  split_ifs
  · exact map_zero (torus_evaluation φ)
  · rfl

private lemma valuation_bound_of_curve_expansion {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : TorusCoordinateRealization R) {a : K} (ha : a ∈ R)
    (k : ℕ) : φ.val (a ^ k) = φ.val a ^ k := by
  simp only [TorusCoordinateRealization.val, ha, pow_mem ha k, ↓reduceDIte]
  exact map_pow (torus_evaluation φ) ⟨a, ha⟩ k

private lemma weighted_system_of_invariant_form {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → sta_100 n}
    {cell : Fin Q.r → Finset ℕ} (hD : Isw_100 g n S₀ Q co cell) {R : Type} [CommRing R] {M : CyclicInvariantDivisor R g n}
    (hM : M.IsForm_1 S₀) (hu : IsUnit (small g : R)) {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : Q.DifferentialGenericPoint (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co)) : (M.map ρ).quadruple_pair_condition := by
  have hd := hD.discr R M Q.base hu hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
  refine (hd L ρ).1 ?_
  obtain ⟨l, hl⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings.2
  refine ⟨l, ?_⟩
  have key : ρ (MvPolynomial.aeval (M.eval2_pderiv_sum_smul_map ∘ co) (Q.δ Q.base l)) =
      MvPolynomial.aeval (ρ ∘ M.eval2_pderiv_sum_smul_map ∘ co) (Q.δ Q.base l) :=
    congrArg (fun F => F (Q.δ Q.base l)) (MvPolynomial.comp_aeval (R := ℤ) (f := M.eval2_pderiv_sum_smul_map ∘ co) ρ.toIntAlgHom)
  rw [key]
  exact hl

private lemma cyclic_divisor_scalar_extension {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → sta_100 n}
    {cell : Fin Q.r → Finset ℕ} (hD : Isw_100 g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    {R R' : Subalgebra ℚ K} (hle : R ≤ R') (M : CyclicInvariantDivisor R g n) (x : Fin Q.N → K)
    (hC : ∀ p, (M.eval2_pderiv_sum_smul_map (co p) : K) = x p) {len : ℕ} (v : Fin len → K)
    (wed_100 : insert 0 (Set.range v) = insert 0 (Set.range (Q.pow x)))
    (h_mem_2323 : ∀ l, v l ∈ R' ∧ (v l)⁻¹ ∈ R') (eva_108 : ∃ l, v l ≠ 0) :
    ∃ B, ∀ φ : TorusCoordinateRealization R', Real.log (exists_bounded_radical_certificate (φ.exi_110 v)) ≤ Real.log (M.map (exists_algebraically_closed_lift hle φ)).paired_integrals_eq_diagonal + B := by
  classical
  refine ⟨Real.log len, fun φ => ?_⟩
  have hnn : ∀ q ∈ (bounded_standard_monomials g n).filter (fun q => 0 < q.weighted_norm_mul_le),
      0 ≤ ‖(M.map (exists_algebraically_closed_lift hle φ)).eval2_pderiv_sum_smul_map q‖ ^ (2 * (small g / q.weighted_norm_mul_le.toNat)) := fun _ _ => by positivity
  have h_loc_5629 : ∀ l, ‖φ.val (v l)‖ ^ 2 ≤ (M.map (exists_algebraically_closed_lift hle φ)).paired_integrals_eq_diagonal := by
    intro l
    by_cases h0 : v l = 0
    · rw [h0, place_val_zero, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    have hmem : v l ∈ insert 0 (Set.range (Q.pow x)) := wed_100 ▸ Set.mem_insert_of_mem _ ⟨l, rfl⟩
    rcases hmem with h | ⟨p, hp⟩
    · exact absurd h h0
    have hwt : 0 < Q.wt p := by
      by_contra hw
      apply h0
      simp only [← hp, System.pow, hw, ↓reduceIte]
    have hq : co p ∈ (bounded_standard_monomials g n).filter (fun q => 0 < q.weighted_norm_mul_le) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · have : co p ∈ (bounded_standard_monomials g n : Set (sta_100 n)) := hD.box.1 ▸ Set.mem_range_self p
        exact this
      · rw [← hD.box.2.1 p]; exact hwt
    have hc : (M.map (exists_algebraically_closed_lift hle φ)).eval2_pderiv_sum_smul_map (co p) = φ.val (x p) := by
      rw [coordinate_factor_map, ← hC p, ← root_weight_apply hle]
    have hxR : x p ∈ R' := hC p ▸ hle (M.eval2_pderiv_sum_smul_map (co p)).2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hq)
    simp only [hc, ← hp, System.pow, hwt, ↓reduceIte]
    rw [valuation_bound_of_curve_expansion φ hxR, norm_pow, ← pow_mul, ← hD.box.2.1 p, hD.deg_101.1, mul_comm]
  obtain ⟨l₀, hl₀⟩ := eva_108
  have hpos : 0 < ‖φ.val (v l₀)‖ ^ 2 := by
    have := specialization_bound_of_alg_size φ hl₀ (h_mem_2323 l₀).1 (h_mem_2323 l₀).2
    positivity
  have h_loc_16538 : exists_bounded_radical_certificate (φ.exi_110 v) = ∑ l, ‖φ.val (v l)‖ ^ 2 := rfl
  have h_le_3549 : ‖φ.val (v l₀)‖ ^ 2 ≤ exists_bounded_radical_certificate (φ.exi_110 v) := by
    rw [h_loc_16538]
    exact Finset.single_le_sum (f := fun l => ‖φ.val (v l)‖ ^ 2) (fun l _ => by positivity)
      (Finset.mem_univ l₀)
  have h_loc_10168 : exists_bounded_radical_certificate (φ.exi_110 v) ≤ len * (M.map (exists_algebraically_closed_lift hle φ)).paired_integrals_eq_diagonal := by
    rw [h_loc_16538]
    calc ∑ l, ‖φ.val (v l)‖ ^ 2 ≤ ∑ _l : Fin len, (M.map (exists_algebraically_closed_lift hle φ)).paired_integrals_eq_diagonal :=
          Finset.sum_le_sum fun l _ => h_loc_5629 l
      _ = len * (M.map (exists_algebraically_closed_lift hle φ)).paired_integrals_eq_diagonal := by simp
  have hM : 0 < (M.map (exists_algebraically_closed_lift hle φ)).paired_integrals_eq_diagonal := lt_of_lt_of_le hpos (h_loc_5629 l₀)
  have hlen : (0 : ℝ) < len := Nat.cast_pos.2 (Fin.pos l₀)
  rw [add_comm, ← Real.log_mul hlen.ne' hM.ne']
  exact Real.log_le_log (lt_of_lt_of_le hpos h_le_3549) h_loc_10168

theorem intermediate_field_comparison_3 : differential_valuation_of_signed_pairings := by
  intro finite_condition_of_radial_contraction exists_bihomogeneous_coordinates table h_arg_5093 square_corner_bounds_reindex uniform_bound_of_projective_generators_1 tower_1 exists_weierstrass_equation g n S₀ Q co cell hg hD K L _ _ _ _ c x hx
    hgen hsplit hc
  have hQ : Q.EquivariantRadialContraction := h_arg_5093 g n S₀ Q co cell hg hD
  obtain ⟨R, x', len, w, h_arg_10736, hx', h_arg_7266, h_ne_zero_401⟩ := square_corner_bounds_reindex Q K L c x hQ hx hsplit hc
  obtain ⟨M, hMf, h_arg_6678⟩ := weighted_monomial_pairing_bound exists_bihomogeneous_coordinates table hg hD x hx R x' hx'
  have hm := trace_constant_pos hQ c
  let P : weighted_sum_condition K := ⟨len, fun i l => (w i l : K), Q.hom_congruence_of_trace_nondegenerate c⟩
  have hRK := h_arg_7266 K R.val.toRingHom
  have eva_108 : ∀ i, ∃ l, P.w i l ≠ 0 := fun i => by
    obtain ⟨l, hl⟩ := hRK.2.1 i
    exact ⟨l, hl⟩
  have hdom : ∀ l, Dominates_1 ℚ (P.w 2) (P.w 3 l) := fun l O _ => (hRK.2.2 O).1 l
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hcomp : (((algebraMap K L).comp R.val.toRingHom) ∘ x') = algebraMap K L ∘ x := by
    funext p; simp [hx']
  refine ⟨P, dvd_rfl, ?_, h_ne_zero_401, fun O _ => ?_⟩
  swap
  · have h_loc_8440 := ((h_arg_7266 L ((algebraMap K L).comp R.val.toRingHom)).2.2 O).2 (hcomp ▸ hsplit)
    rw [hcomp] at h_loc_8440
    exact ⟨fun a ha => (h_loc_8440.1 a).1 ha, fun hg => h_loc_8440.2.1 hg⟩
  classical
  have hu := small_scalar_is_unit R g
  have : Countable R := countable_of_fg_subalgebra h_arg_10736
  have h_loc_16633 : SignExponentEncoding Q (M.eval2_pderiv_sum_smul_map ∘ co) w (Q.hom_congruence_of_trace_nondegenerate c) := h_arg_6678 ▸ h_arg_7266
  have hsmooth : M.Smooth_1 := fun L _ _ ρ hρ => by
    have : CharZero L := charZero_of_injective_ringHom hρ
    exact (weighted_system_of_invariant_form hD hMf hu ρ (h_loc_16633 L ρ).1).1
  have hinj : Function.Injective M.val := by
    let ρ : R →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp R.val.toRingHom
    have hA := (weighted_system_of_invariant_form hD hMf hu ρ (h_loc_16633 _ ρ).1).2
    exact fun i j hij => hA (congrArg (fun v => ρ ∘ v) hij)
  obtain ⟨h, log_height_linear_family, h_le_893⟩ := tower_1 g n R M hg hMf.2 hsmooth hinj
  obtain ⟨G, hG⟩ := h_arg_10736
  refine ⟨hm, eva_108, hdom, fun k ξ => ?_⟩
  have hξ : ∀ i, ∃ r s : MvPolynomial (Fin Q.N) ℚ,
      ξ i = MvPolynomial.aeval x r / MvPolynomial.aeval x s := fun i =>
    (IntermediateField.mem_adjoin_range_iff ℚ x (ξ i)).1 (show ξ i ∈ V.EffectiveForm_1.gen x from hgen ▸ IntermediateField.mem_top)
  choose r s hrs using hξ
  refine ⟨G ∪ insert (h : K)⁻¹ (Finset.univ.image fun i => (MvPolynomial.aeval x (s i))⁻¹),
    fun D R' U hU _ hTR h_loc_11357 => ?_⟩
  have hle : R ≤ R' := hG ▸ Algebra.adjoin_le fun a ha => hTR a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have com_102 : ∀ a : R, (fun φ => exists_algebraically_closed_lift hle φ a) = TorusCoordinateRealization.val (a : K) :=
    fun a => funext fun φ => root_weight_apply hle φ a
  have orbit_height : ∀ a : R, U.is_differentiable_function fun φ => exists_algebraically_closed_lift hle φ a := fun a => by
    rw [com_102]; exact hU.germ_control_of_bounded_norm _ (hle a.2)
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 ⟨G, hG⟩
  have h_loc_9801 := uniform_bound_of_projective_generators_1 g n S₀ Q co cell hg hD R M len (Q.hom_congruence_of_trace_nondegenerate c) k w (TorusCoordinateRealization R') U (exists_algebraically_closed_lift hle) hMf hm
    h_loc_16633 hU.matrix_bound_of_analytic_bound.1 orbit_height
  have hwt : ∀ i, weighted_norm_mul_le (exists_algebraically_closed_lift hle) (w i) = P.exists_embedding_transcendental_image i := fun i => funext fun φ => by
    simp only [weighted_norm_mul_le, weighted_sum_condition.exists_embedding_transcendental_image, root_weight_apply]
    rfl
  have hψ : ((Q.hom_congruence_of_trace_nondegenerate c : ℝ)⁻¹ • (weighted_norm_mul_le (exists_algebraically_closed_lift hle) (w 0) - weighted_norm_mul_le (exists_algebraically_closed_lift hle) (w 1))) = P.ψ := by
    rw [hwt, hwt]; rfl
  have hθ : weighted_norm_mul_le (exists_algebraically_closed_lift hle) (w 2) - weighted_norm_mul_le (exists_algebraically_closed_lift hle) (w 3) = P.θ := by
    rw [hwt, hwt]; rfl
  rw [hψ, hθ] at h_loc_9801
  have hcont : ∀ a : R, Continuous fun φ => exists_algebraically_closed_lift hle φ a := fun a => by
    rw [com_102]
    exact (continuous_apply (a : K)).comp (continuous_induced_dom (f := fun (φ : TorusCoordinateRealization R') (s : K) => φ.val s))
  have hh : ∀ φ, exists_algebraically_closed_lift hle φ h ≠ 0 := fun φ => by
    rw [root_weight_apply]
    exact specialization_bound_of_alg_size φ (fun h' => log_height_linear_family (Subtype.ext h')) (hle h.2) (hTR _ (by simp))
  obtain ⟨A, h_loc_21134, dif_105⟩ := h_le_893 k (TorusCoordinateRealization R') U (exists_algebraically_closed_lift hle) P.ψ P.θ hcont hh hU.matrix_bound_of_analytic_bound orbit_height h_loc_9801
  have h_mem_652 : ∀ i l, P.w i l ∈ R' ∧ (P.w i l)⁻¹ ∈ R' := h_loc_11357
  have hme_109 := separated_basis_data_of_nonzero_row hU P h_mem_652 eva_108
  have h_loc_6580 : U.IsMeromorphicUnitAtCusp P.ψ := Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span (hme_109 0)) (Submodule.subset_span (hme_109 1)))
  have h_loc_22925 : U.IsMeromorphicUnitAtCusp P.θ :=
    Submodule.sub_mem _ (Submodule.subset_span (hme_109 2)) (Submodule.subset_span (hme_109 3))
  have complex_function_pairing : ∀ φ, (M.map (exists_algebraically_closed_lift hle φ)).IsForm_1 S₀ ∧ IsIntegrallyClosed (M.map (exists_algebraically_closed_lift hle φ)).ring :=
    fun φ => ⟨is_form_map exists_bihomogeneous_coordinates hg hMf _, (weighted_system_of_invariant_form hD hMf hu _ (h_loc_16633 ℂ (exists_algebraically_closed_lift hle φ)).1).1⟩
  have h_loc_16179 : ∀ q, U.is_differentiable_function fun φ => (M.map (exists_algebraically_closed_lift hle φ)).eval2_pderiv_sum_smul_map q := fun q => by
    simp only [coordinate_factor_map]; exact orbit_height (M.eval2_pderiv_sum_smul_map q)
  refine ⟨⟨A, h_loc_21134, dif_105⟩, ?_, ?_⟩
  · intro Y _ V ι hV h_loc_21181 h_le_6507 h_arg_3296 h_arg_9208
    have hb := finite_condition_of_radial_contraction.bounded k (TorusCoordinateRealization R') Y U V ι A P.ψ P.θ hU.matrix_bound_of_analytic_bound.1 hV.1 h_loc_21181 h_le_6507 h_arg_3296 h_loc_6580 h_loc_22925
      (theta_nonneg_of_dominates hU P h_mem_652 eva_108 hdom) h_loc_21134 dif_105 h_arg_9208
    have h_exists_154 := (finite_condition_of_radial_contraction.differential_family_estimate_2 k (TorusCoordinateRealization R') U hU.matrix_bound_of_analytic_bound.1).2 1 Y V ι hV.1 h_loc_21181 h_le_6507 h_arg_3296
    obtain ⟨E, hE⟩ := (exists_weierstrass_equation g n 1 S₀ Y V (fun y => M.map (exists_algebraically_closed_lift hle (ι y))) (P.ψ ∘ ι) hg hV
      (h_exists_154.2.2.2 _ h_loc_6580) (fun q => h_exists_154.2.1 _ (h_loc_16179 q)) (fun y _ => complex_function_pairing (ι y))
      (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, h_loc_11950, -⟩ := (h_loc_9801 (ι ∘ σ) (h_exists_154.1 σ hσ)).1
        exact ⟨N, e, C', hC', h_loc_11950⟩)).2 rfl hb.1 hb.2
    have h_loc_5162 : ∀ p, x p ∈ R' := fun p => hx' p ▸ hle (x' p).2
    have h_loc_4054 : ∀ y ∈ V.Ω, ∀ p, (ι y).val (x p) = E.eval2_pderiv_sum_smul_map (co p) := fun y hy p => by
      rw [← hE y hy, coordinate_factor_map, root_weight_apply, ← hx' p, ← h_arg_6678]; rfl
    by_cases hV0 : V.Ω.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hV0
      refine ⟨U.p (ι y₀), fun y hy => ?_⟩
      rw [hU.proj]
      funext i
      simp only [TorusCoordinateRealization.exi_110, hrs]
      exact torus_eval_eq_of_agree x h_loc_5162 (r i) (s i) (hTR _ (by simp)) _ _ fun p => by
        rw [h_loc_4054 y hy, h_loc_4054 y₀ hy₀]
    · exact ⟨0, fun y hy => (hV0 ⟨y, hy⟩).elim⟩
  · intro ε hε
    have hW := (exists_weierstrass_equation g n k S₀ (TorusCoordinateRealization R') U (fun φ => M.map (exists_algebraically_closed_lift hle φ)) P.ψ hg hU.matrix_bound_of_analytic_bound h_loc_6580 h_loc_16179
      (fun φ _ => complex_function_pairing φ) (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, h_loc_11950, -⟩ := (h_loc_9801 σ hσ).1
        exact ⟨N, e, C', hC', h_loc_11950⟩)).1 ε hε
    obtain ⟨B, hB⟩ := cyclic_divisor_scalar_extension hD hle M x (fun p => by rw [← hx' p, ← h_arg_6678]; rfl) (P.w 4) h_ne_zero_401 (h_mem_652 4)
      (eva_108 4)
    refine effective_form_mono hW ⟨B, fun φ _ => ?_⟩
    have := hB φ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hD.deg_101.2, weighted_sum_condition.exists_embedding_transcendental_image]
    push_cast
    linarith

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
