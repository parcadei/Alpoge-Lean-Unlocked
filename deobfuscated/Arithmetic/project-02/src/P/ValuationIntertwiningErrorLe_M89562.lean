import P.SubspaceDivisorData_M90111

noncomputable section
namespace w_arith.UniformTestBounds.ValuationLattice_1
open has_bounded_polynomial_representation.V Module IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

abbrev valuation_intertwining_error_le (c : ResidueDerivationData_1 W f) : Type := (V : ↥(exists_bounded_irreducible_cover W f)) → ↥(galois_double_theta_translate (c.E V.1))

theorem exists_witness_of_projection_eq {V : ValuationExtensionWithFrame L W} (b : PolynomialIdentityWitness L W) (e : b.1 = V) : ∃ P, b = ⟨V, P⟩ := by
  subst e
  exact ⟨b.2, rfl⟩

theorem finite_place_le_one_of_mem (c : ResidueDerivationData_1 W f) {b : PolynomialIdentityWitness L W} (hb : b.1 ∈ exists_bounded_irreducible_cover W f) {z : b.1.extended_coordinate_values}
    (hz : z ∈ galois_double_theta_translate (c.E b.1)) : b.2.1 (z / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) ≤ 1 := by
  have t0 : b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f)) ≠ 0 := b.1.residue_ne_zero_iff_valuation_eq_one.2 (c.unit b hb)
  have hz' : b.2.1 z ≤ WithZero.exp (c.E b.1 b.2) := mem_divisor_space_iff.1 hz b.2
  rw [c.closed b hb, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, neg_neg, WithZero.exp_log ((map_ne_zero _).2 t0)] at hz'
  rw [map_div₀]
  exact div_le_one_of_le₀ hz' zero_le

theorem finite_place_approximation {V : ValuationExtensionWithFrame L W} (P : PadicComplexValuation (ResidueField W) V.extended_coordinate_values) : P.ev 0 = 0 := P.eval_eq_quadratic_remainder (by simp)

variable [IsAlgClosed (ResidueField W)] [∀ V : ValuationExtensionWithFrame L W, Mie_100 (ResidueField W) V.extended_coordinate_values]

theorem ev_algebra_map_mul {V : ValuationExtensionWithFrame L W} (P : PadicComplexValuation (ResidueField W) V.extended_coordinate_values) {z : V.extended_coordinate_values} (hz : P.1 z ≤ 1)
    (a : ResidueField W) : P.ev (algebraMap _ _ a * z) = a * P.ev z := by
  rw [P.ev_mul_congr (valuation_algebra_map_le_one_3 P a) hz, P.eval_eq_quadratic_remainder (a := a) (by simp)]

theorem normalized_residue_evaluation (c : ResidueDerivationData_1 W f) {b : PolynomialIdentityWitness L W} (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (z z' : ↥(galois_double_theta_translate (c.E b.1))) :
    b.2.ev (((z + z' : ↥(galois_double_theta_translate (c.E b.1))) : b.1.extended_coordinate_values) / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) =
      b.2.ev ((z : b.1.extended_coordinate_values) / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) + b.2.ev ((z' : b.1.extended_coordinate_values) / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) := by
  rw [Submodule.coe_add, add_div]
  exact b.2.ev_add (finite_place_le_one_of_mem c hb z.2) (finite_place_le_one_of_mem c hb z'.2)

theorem scaled_residue_evaluation (c : ResidueDerivationData_1 W f) {b : PolynomialIdentityWitness L W} (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (a : ResidueField W)
    (z : ↥(galois_double_theta_translate (c.E b.1))) : b.2.ev (((a • z : ↥(galois_double_theta_translate (c.E b.1))) : b.1.extended_coordinate_values) / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) =
      a * b.2.ev ((z : b.1.extended_coordinate_values) / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f))) := by
  rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc]
  exact ev_algebra_map_mul _ (finite_place_le_one_of_mem c hb z.2) a

def normalized_residue_map (c : ResidueDerivationData_1 W f) {b : PolynomialIdentityWitness L W} (hb : b.1 ∈ exists_bounded_irreducible_cover W f) :
    ↥(galois_double_theta_translate (c.E b.1)) →ₗ[ResidueField W] ResidueField W where
  toFun z := b.2.ev ((z : b.1.extended_coordinate_values) / b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f)))
  map_add' z z' := normalized_residue_evaluation c hb z z'
  map_smul' a z := scaled_residue_evaluation c hb a z

def residue_evaluation_linear_map (c : ResidueDerivationData_1 W f) (N : Finset (PolynomialIdentityWitness L W)) (hN : ∀ b ∈ N, b.1 ∈ exists_bounded_irreducible_cover W f) :
    valuation_intertwining_error_le c →ₗ[ResidueField W] (↥N → ResidueField W) :=
  LinearMap.pi fun b : ↥N => (normalized_residue_map c (hN _ b.2)).comp (LinearMap.proj (⟨b.1.1, hN _ b.2⟩ : ↥(exists_bounded_irreducible_cover W f)))

theorem local_coordinate_ratio (c : ResidueDerivationData_1 W f) (N : Finset (PolynomialIdentityWitness L W)) (hN : ∀ b ∈ N, b.1 ∈ exists_bounded_irreducible_cover W f) (y : valuation_intertwining_error_le c)
    (b : ↥N) : residue_evaluation_linear_map c N hN y b = b.1.2.ev ((y ⟨b.1.1, hN _ b.2⟩ : b.1.1.extended_coordinate_values) / b.1.1.dist_le_of_rare_residue_error (c.t (b.1.exists_column_choice_for_det_product f))) :=
  rfl

variable [CharZero (ResidueField W)]

theorem valuation_degree_bound_aux (blo_104 : NormalizedMomentBounds) (c : ResidueDerivationData_1 W f) (N : Finset (PolynomialIdentityWitness L W)) (hN : ∀ b ∈ N, b.1 ∈ exists_bounded_irreducible_cover W f)
    (V : ValuationExtensionWithFrame L W) (hV : V ∈ exists_bounded_irreducible_cover W f)
    (hd : 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (wed_100 : ∀ b : ↥N, b.1.1 ≠ V → v b = 0) :
    v ∈ LinearMap.range (residue_evaluation_linear_map c N hN) := by
  let weighted_residue_transform : Finset (PadicComplexValuation (ResidueField W) V.extended_coordinate_values) := N.preimage (fun P => (⟨V, P⟩ : PolynomialIdentityWitness L W))
    (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have h_loc_19944 : ∀ P, P ∈ weighted_residue_transform ↔ (⟨V, P⟩ : PolynomialIdentityWitness L W) ∈ N := fun P => Finset.mem_preimage
  let a : PadicComplexValuation (ResidueField W) V.extended_coordinate_values → ResidueField W := fun P =>
    if hP : P ∈ weighted_residue_transform then v ⟨⟨V, P⟩, (h_loc_19944 P).1 hP⟩ else 0
  let tt : PadicComplexValuation (ResidueField W) V.extended_coordinate_values → V.extended_coordinate_values := fun P => V.dist_le_of_rare_residue_error (c.t (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ f))
  let α : PadicComplexValuation (ResidueField W) V.extended_coordinate_values → V.extended_coordinate_values := fun P => if P ∈ weighted_residue_transform then algebraMap _ _ (a P) * tt P else 0
  let E' : Isr_100 (ResidueField W) V.extended_coordinate_values := c.E V - ∑ P ∈ weighted_residue_transform, field_range_le_of_ratios_generate P
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ P ∈ weighted_residue_transform, c.E V P - 1 ≥ E' P := by
    intro P hP
    have : (field_range_le_of_ratios_generate P) P ≤ (∑ P' ∈ weighted_residue_transform, field_range_le_of_ratios_generate P') P := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun P' => (field_range_le_of_ratios_generate P') P)
        (fun P' _ => Finsupp.single_nonneg.2 zero_le_one P) hP
    rw [Finsupp.single_eq_same] at this
    simp only [E', Finsupp.sub_apply]
    omega
  have h_le_7954 : E' ≤ c.E V := sub_le_self _ (Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 zero_le_one)
  have hcard : weighted_residue_transform.card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : PolynomialIdentityWitness L W))
      (fun P hP => Finset.mem_filter.2 ⟨(h_loc_19944 P).1 hP, rfl⟩) (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry (ResidueField W) V.extended_coordinate_values : ℤ) - 1 ≤ E'.degree := by
    simp only [E', map_sub, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : V.g = prime_matrix_condition_of_siegel_geometry (ResidueField W) V.extended_coordinate_values := rfl
    omega
  have exc_101 : ∀ P, tt P ≠ 0 := fun P => V.residue_ne_zero_iff_valuation_eq_one.2 (c.unit ⟨V, P⟩ hV)
  have nonvanishing_on_closed_ball_of_frequently : ∀ P, c.E V P = -P.valuation_pow_degree_le_of_total_degree_le (tt P) := fun P => c.closed ⟨V, P⟩ hV
  have hα : α ∈ period_map_absolute_value_bound (c.E V) := by
    intro P
    by_cases hP : P ∈ weighted_residue_transform
    · simp only [α, hP, ite_true]
      rw [nonvanishing_on_closed_ball_of_frequently P, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, neg_neg, WithZero.exp_log ((map_ne_zero _).2 (exc_101 P)), map_mul]
      exact mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P _)
    · simp only [α, hP, ite_false, map_zero]
      exact zero_le
  obtain ⟨x, hx, hxE⟩ := (blo_104 (ResidueField W) V.extended_coordinate_values).2 (c.E V) E' h_le_7954 exists_weighted_homogeneous_monic_relation α hα
  refine ⟨Pi.single ⟨V, hV⟩ ⟨x, hx⟩, funext ?_⟩
  rintro ⟨exi_122, hb⟩
  rw [local_coordinate_ratio]
  by_cases e : exi_122.1 = V
  · obtain ⟨P, rfl⟩ := exists_witness_of_projection_eq exi_122 e
    have hP : P ∈ weighted_residue_transform := (h_loc_19944 P).2 hb
    change P.ev (((Pi.single (M := fun V : ↥(exists_bounded_irreducible_cover W f) => ↥(galois_double_theta_translate (c.E V.1))) ⟨V, hV⟩ ⟨x, hx⟩ ⟨V, hV⟩ :
      ↥(galois_double_theta_translate (c.E V))) : V.extended_coordinate_values) / tt P) = v ⟨⟨V, P⟩, hb⟩
    rw [Pi.single_eq_same]
    change P.ev (x / tt P) = v ⟨⟨V, P⟩, hb⟩
    have hva : a P = v ⟨⟨V, P⟩, hb⟩ := dite_eq_left hP
    rw [← hva]
    apply PadicComplexValuation.eval_eq_quadratic_remainder
    have h1 : P.1 (α P - x) ≤ WithZero.exp (E' P) := hxE P
    simp only [α, hP, ite_true] at h1
    set z := algebraMap (ResidueField W) V.extended_coordinate_values (a P) * tt P - x with hz
    have e2 : x / tt P - algebraMap (ResidueField W) V.extended_coordinate_values (a P) = -(z / tt P) := by
      rw [hz]
      field_simp [exc_101 P]
      ring
    rw [e2, Valuation.map_neg]
    by_cases z0 : z = 0
    · rw [z0, zero_div, map_zero]
      exact zero_lt_one
    · rw [P.valuation_eq_exp_neg_valuation_exponent z0, WithZero.exp_le_exp] at h1
      have h2 := exists_ad_nilpotent_eigenvector_of_row_pairings P hP
      rw [nonvanishing_on_closed_ball_of_frequently P] at h2
      rw [← PadicComplexValuation.valuation_factor_pos_of_finite _ (div_ne_zero z0 (exc_101 P)), div_eq_mul_inv, PadicComplexValuation.valuation_exponent_mul _ z0 (inv_ne_zero (exc_101 P)),
        ← zpow_neg_one, PadicComplexValuation.valuation_exponent_zpow_1]
      linarith
  · rw [wed_100 ⟨exi_122, hb⟩ e, Pi.single_eq_of_ne (fun h => e (congrArg Subtype.val h))]
    simp only [ZeroMemClass.coe_zero, zero_div]
    exact finite_place_approximation _

theorem irreducible_cover_bound (blo_104 : NormalizedMomentBounds) (c : ResidueDerivationData_1 W f) (N : Finset (PolynomialIdentityWitness L W)) (hN : ∀ b ∈ N, b.1 ∈ exists_bounded_irreducible_cover W f)
    [Fintype ↥(exists_bounded_irreducible_cover W f)] (G : Set (ValuationExtensionWithFrame L W))
    (hG : ∀ V ∈ exists_bounded_irreducible_cover W f, V ∈ G → 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (wed_100 : ∀ b : ↥N, b.1.1 ∉ G → v b = 0) :
    v ∈ LinearMap.range (residue_evaluation_linear_map c N hN) := by
  have e : v = ∑ V : ↥(exists_bounded_irreducible_cover W f), fun b : ↥N => if b.1.1 = V.1 then v b else 0 := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨b.1.1, hN _ b.2⟩ : ↥(exists_bounded_irreducible_cover W f))]
    · simp
    · intro V _ eva_108
      have : ¬ b.1.1 = V.1 := fun e => eva_108 (Subtype.ext e.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun V _ => ?_
  by_cases h_le_420 : V.1 ∈ G
  · exact valuation_degree_bound_aux blo_104 c N hN V.1 V.2 (hG _ V.2 h_le_420) _ (fun b hb => by simp [hb])
  · have : (fun b : ↥N => if b.1.1 = V.1 then v b else 0) = 0 := by
      funext b
      split_ifs with hb
      · exact wed_100 b (hb ▸ h_le_420)
      · rfl
    rw [this]
    exact Submodule.zero_mem _

end w_arith.UniformTestBounds.ValuationLattice_1
