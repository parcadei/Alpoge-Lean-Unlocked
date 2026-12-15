import P.ResidueModelPolynomialVectorCondition_M19499
import P.ResidueCongrMul_M99462
import P.PowMulMemOfSpanMulLe_M08025
import P.ExistsLipschitzRemainder_M94939
import P.ExistsUniformTraceBound_M18476

noncomputable section

open Set

namespace w_arith.HeightTransfer_1

open MvPolynomial V.SchemeSetting_1 PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.DenseRationalPlaceSystem integral_chart_condition_of_cone_lift
open Hyperbolic_1 (Dominates_1)

theorem exists_clopen_coordinate_chart {K ι : Type} [Field K] [CharZero K] [Finite ι] {n : ℕ} (h : exists_clopen_chart_over_subalgebra) (A : Int_103 ℚ K n)
    (model : Nonempty (ProjectiveImageCriterion ℚ K)) (t : ι → K) : ∃ (R : Subalgebra ℚ K) (U : BoundaryClosedFlags (TorusCoordinateRealization R) n),
      ClopenCoordinateChart U A.coordinate_derivation A.D ∧ A.AuxiliarySizeBounds R ∧ ∀ i, t i ∈ R ∧ (t i)⁻¹ ∈ R := by
  let g : Fin A.M ⊕ (Fin 2 × Fin 2) ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K := Sum.elim A.w
    (Sum.elim (fun p => ![0, 1] p.1 - ![0, 1] p.2) (Sum.elim A.compact_chart_density_gluing (Sum.elim (fun p => A.z p.1 p.2) t)))
  obtain ⟨R, U, real, hg⟩ := h ℚ K _ n A.coordinate_derivation A.D (Sum.elim g fun i => (g i)⁻¹) model A.basis A.dual
  refine ⟨R, U, real, ⟨fun i => hg (.inl (.inl i)), fun i => ⟨?_, fun j => hg (.inr (.inr (.inl (i, j))))⟩, fun b =>
    ⟨hg (.inr (.inl (A.s b))), hg (.inl (.inr (.inr (.inl b)))), hg (.inr (.inr (.inr (.inl b)))),
      fun i => hg (.inr (.inr (.inr (.inr (.inl (b, i))))))⟩⟩,
    fun i => ⟨hg (.inl (.inr (.inr (.inr (.inr i))))), hg (.inr (.inr (.inr (.inr (.inr i)))))⟩⟩
  fin_cases i
  exacts [R.zero_mem, R.one_mem]

theorem trace_mul_mem_adjoin (h : ValuationGrowthHypotheses) (atlas : exists_integral_indexed_sum_data) (cocycles : local_differential_bound) (frame : valued_differential_condition)
    (principal : effective_form_and_flag_transfer) (valuation_cover_family : local_derivation_condition_2) (exi_138 : valuation_differential_bound_1) (form : torus_flag_valuation_bound) (mem_range_of_mem_all_dvr : mem_base_ring_of_valuation_tests) :
    packing_polynomial_relation_1 := by
  rintro M r N m k B e X v hB ⟨j₀, ne⟩ ⟨s, q, s₀, q₀, sec⟩
  by_cases all : ∀ i, v i = 0
  · exact ⟨1, one_ne_zero, fun i O b a c d => (sec i O b a c d).imp fun u hu => ⟨hu.1, by simp [all], hu.2.2⟩⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 all
  obtain ⟨L, ε, exists_theta_mem_mul_with_smul_identity⟩ : ∃ (L : ℕ) (ε : Fin L → Fin N × Fin r × Fin (M + 1)), Function.Surjective ε :=
    ⟨_, (Fintype.equivFin _).symm, Equiv.surjective _⟩
  choose η hη using exists_theta_mem_mul_with_smul_identity
  let P : weighted_sum_condition X.K := ⟨L, ![fun l => v (ε l).1, fun _ => 1, fun l => X.x (ε l).2.2 ^ ∑ j, e j,
    fun l => X.lift_invariant_family B e (ε l).2.1 (ε l).2.2, fun l => X.x (ε l).2.2], 1⟩
  have w₀ : ∀ z, P.w 0 (η z) = v z.1 := fun z => show v (ε (η z)).1 = _ by rw [hη]
  have w₂ : ∀ z, P.w 2 (η z) = X.x z.2.2 ^ ∑ j, e j := fun z => show X.x (ε (η z)).2.2 ^ ∑ j, e j = _ by rw [hη]
  have w₃ : ∀ z, P.w 3 (η z) = X.lift_invariant_family B e z.2.1 z.2.2 := fun z =>
    show X.lift_invariant_family B e (ε (η z)).2.1 (ε (η z)).2.2 = _ by rw [hη]
  have w₄ : ∀ z, P.w 4 (η z) = X.x z.2.2 := fun z => show X.x (ε (η z)).2.2 = _ by rw [hη]
  have model : Nonempty (ProjectiveImageCriterion ℚ X.K) :=
    let Y := complex_coordinate_relation_1.exi_114 X.one X.top X.D hB ⟨j₀, ne⟩
    ⟨⟨M, Y.x, Y.x_zero, Y.x_ne, Y.integral_comparison_eq⟩⟩
  have trdeg : HasTrdeg_1 ℚ X.K X.n := ⟨_, X.basis⟩
  obtain ⟨A, a, l, lie_representation_subquotient⟩ := atlas ℚ X.K X.n P model trdeg (fun i => ⟨η (i₀, j₀, 0), by
    fin_cases i
    exacts [(w₀ _).trans_ne hi₀, one_ne_zero, (w₂ _).trans_ne (by simp [X.one]),
      (w₃ _).trans_ne (by simpa [EquivariantResidueModel.lift_invariant_family, X.one] using ne), (w₄ _).trans_ne (by simp [X.one])]⟩) fun l O _ => by
    obtain ⟨b, hb, hx⟩ := X.exists_siegel_combination_matrix O
    exact ⟨η (i₀, j₀, b), (X.valuation_lift_invariant_family_le hB O hb hx _ _).trans ((mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O hx _))).trans_eq (congrArg _ (w₂ (i₀, j₀, b)).symm))⟩
  obtain ⟨c, glue, compact_chart_density_gluing, lead⟩ := cocycles ℚ X.K X.n P A a l lie_representation_subquotient
  obtain ⟨γ, γ₀, hγ⟩ := ((h.aev_100 ℚ X.K X.n).2 A.D).2.2 X.D
  have hz := fun b i => (A.exists_chart_for_parameter_fiber b).2.mem i
  have regular : ∀ b i, v i ^ s * q / (P.w 4 (l b 4) ^ (k * s) * (γ * integral_polynomial_coefficient A a b) ^ (m * s)) ∈ A.ring b := by
    intro b i
    obtain ⟨D, dual⟩ := (h.aev_100 ℚ X.K X.n).1 (A.z b) (glue.2 b).2.1
    obtain ⟨δ, -, hδ⟩ := ((h.aev_100 ℚ X.K X.n).2 D).2.2 A.D
    have eq : δ = A.compact_chart_density_gluing b := by
      have h₁ := prod_mul_derivation_height_eq_det A.D fun i => (hz b i).2
      rw [hδ, mul_left_comm, prod_mul_derivation_height_eq_det D fun i => (hz b i).2,
        show (Matrix.of fun i j => D j (A.z b i)) = 1 from Matrix.ext fun i j => dual i j, Matrix.det_one, mul_one] at h₁
      exact h₁
    have mono := mul_mem (show _ ∈ A.ring b from (lie_representation_subquotient b).2.2.2)
      (show _ ∈ A.ring b from ((lie_representation_subquotient b).1 2).2 (η (i₀, j₀, (ε (l b 4)).2.2)))
    rw [w₂, div_div_eq_mul_div, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ ((lie_representation_subquotient b).1 2).1] at mono
    rw [integral_polynomial_coefficient, ← mul_div_assoc]
    exact (sec i).pow_mul_mem_of_span_mul_le mem_range_of_mem_all_dvr hB (A.ring b) (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩) (A.exists_chart_for_parameter_fiber b).1
      (glue.2 b).2.2.1 (glue.2 b).2.1 (fun i => (hz b i).1) (A.exists_chart_for_parameter_fiber b).2.span D dual
      (fun u => by rw [← residue_value_eq, hγ, hδ, eq, mul_assoc]) (a b) ((lie_representation_subquotient b).1 4).1
      (fun i => w₄ (i₀, j₀, i) ▸ ((lie_representation_subquotient b).1 4).2 _) ((lie_representation_subquotient b).1 3).1 mono
  let T : Fin X.n → Fin L := fun i => η (i₀, j₀, X.T i)
  have h_ne_zero_1019 : exists_section_derivative_matrix A.D (P.w 4 ∘ T) ≠ 0 := (((h.aev_100 ℚ X.K X.n).2 A.D).2.1 trdeg _).1
    ((funext fun i => w₄ (i₀, j₀, X.T i) : P.w 4 ∘ T = X.x ∘ X.T) ▸ X.basis)
  obtain ⟨R, U, real, val_111, ht⟩ := exists_clopen_coordinate_chart h.dense_rational_place_criterion A model (ι := (Fin 5 × Fin L) ⊕ Fin A.N ⊕ Fin 2)
    (Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun b => A.σ b ^ c * integral_polynomial_coefficient A a b)
      ![q / γ ^ (m * s), exists_section_derivative_matrix A.D (P.w 4 ∘ T)]))
  have hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ht (.inl (i, l))
  obtain ⟨b₀, -⟩ := glue.1 ⊤ fun _ => trivial
  have effective_form_of_parameter_identities : U.EffectiveForm_1 (target A P a U c m 1 0 k) := by
    refine ⟨s, s₀, ?_⟩
    have eq : (s : ℝ) • target A P a U c m 1 0 k = target A P a U c (m * s) s 0 (k * s) := by
      funext φ
      simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [eq]
    refine integral_derivation_coordinates A P a c _ s _ real val_111.1 hw (fun b => (ht (.inr (.inl b))).1) b₀ (ht (.inr (.inl b₀))).2
      (mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (compact_chart_density_gluing b₀).1) ((w₀ (i₀, j₀, 0)).trans_ne hi₀) rfl (q := q / γ ^ (m * s))
      (ht (.inr (.inr 0))).1 (ht (.inr (.inr 0))).2 (div_ne_zero q₀ (pow_ne_zero _ γ₀)) fun z O hO => ?_
    obtain ⟨b, hb⟩ := glue.1 O hO
    have σ₀ : A.σ b ≠ 0 := A.ne b
    have h_loc_16306 := (compact_chart_density_gluing b).1
    have x₀ := ((lie_representation_subquotient b).1 4).1
    refine ⟨(b, l b 4), (div_mem_iff_valuation_le O (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ σ₀) h_loc_16306))
      (pow_ne_zero _ x₀))).1 ?_⟩
    convert mul_mem (hb _ (regular b (ε z.1).1))
      (pow_mem (hb (A.w (A.o z.2) / A.σ b) (Algebra.subset_adjoin ⟨A.o z.2, rfl⟩)) (c * (m * s))) using 1
    rw [show P.w 0 z.1 = v (ε z.1).1 from rfl]
    simp only [mul_pow, div_pow, ← pow_mul]
    field_simp
  have absolute_value_extension_estimate := target_decay_bound h principal valuation_cover_family ℚ X.K X.n c P A a l R U lie_representation_subquotient glue compact_chart_density_gluing lead val_111 hw real one_pos
  obtain ⟨g, hg, g₀⟩ := exi_138 X.n L (TorusCoordinateRealization R) U (fun i => TorusCoordinateRealization.val (P.w 4 i)) T _ real.matrix_bound_of_analytic_bound
    (fun i => real.germ_control_of_bounded_norm _ (hw 4 i).1) (h.projection ℚ X.K X.n R U A.coordinate_derivation (P.w 4 ∘ T) A.D real (fun i => (hw 4 _).1)
      h_ne_zero_1019 (ht (.inr (.inr 1))).2).1 (absolute_value_extension_estimate m 1 k).1 effective_form_of_parameter_identities
  have eq : target A P a U c m 1 0 k + ((X.n : ℝ) + 1) • (fun φ => Real.log (1 + sq_le_sum_norm_pow_sq (fun i => TorusCoordinateRealization.val (P.w 4 i)) φ)) =
      target A P a U c m 1 0 (k + (X.n + 1)) := by
    funext φ
    have wed_100 : (fun i => TorusCoordinateRealization.val (P.w 4 i) φ) = TorusCoordinateRealization.exi_110 (P.w 4) φ := rfl
    simp only [target, weighted_sum_condition.exi_138, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, wed_100, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [eq] at hg
  obtain ⟨f, f₀, hf⟩ := form ℚ X.K X.n c P A a l R U lie_representation_subquotient glue compact_chart_density_gluing lead val_111 hw real one_pos (m + 1) 1 0 _
    ⟨g, (absolute_value_extension_estimate m 1 _).2 hg, g₀⟩
  refine ⟨f * γ ^ (m + 1), mul_ne_zero f₀ (pow_ne_zero _ γ₀), fun i O b hO hb hx => ?_⟩
  obtain ⟨d, hd⟩ := glue.1 O hO.1
  obtain ⟨u, units, hu⟩ := frame ℚ X.K X.n (A.z d) (a d) A.D O fun i => ⟨hd _ (hz d i).1, (hz d i).2⟩
  replace hu : O.valuation (X.hilbert_growth_and_card_bound u) = O.valuation γ * O.valuation (integral_polynomial_coefficient A a d) := by
    rw [← residue_value_eq, hγ, map_mul, hu]
    rfl
  have u₀ : X.hilbert_growth_and_card_bound u ≠ 0 := (map_ne_zero O.valuation).1
    (hu ▸ mul_ne_zero ((map_ne_zero _).2 γ₀) ((map_ne_zero _).2 (compact_chart_density_gluing d).1))
  have le := fun i => (div_mem_iff_valuation_le O hb).1 (hx i)
  refine ⟨u, u₀, (div_mem_iff_valuation_le O (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ u₀))).2 ?_, fun ⟨j, hj⟩ => units ?_⟩
  · obtain ⟨l', hl'⟩ := hf O d hd _ (by simpa [X.one] using le 0) (fun p => le _) (η (i, j₀, 0)) (η (i, j₀, 0))
    rw [w₀, pow_one, pow_zero, mul_one, show P.w 1 l' = 1 from rfl, map_one, one_pow, one_mul] at hl'
    rw [← mul_assoc, map_mul, map_mul O.valuation (_ ^ _), map_pow, map_pow, map_pow, hu, mul_pow,
      mul_comm (O.valuation γ ^ _), ← mul_assoc]
    exact mul_le_mul' hl' le_rfl
  · have h₃ := (div_mem_iff_valuation_le O ((lie_representation_subquotient d).1 3).1).1 (hd _ (((lie_representation_subquotient d).1 3).2 (η (i, j, b))))
    rw [w₃, X.valuation_lift_eq_mul hB O hb, hj, div_self hb, map_one, one_pow, one_mul, one_mul, map_pow] at h₃
    refine le_trans ?_ ((div_mem_iff_valuation_le O (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz d i).2)).1
      (hd _ (lie_representation_subquotient d).2.2.1))
    rw [map_div₀, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((lie_representation_subquotient d).1 2).1))]
    exact ((map_pow _ _ _).trans_le (pow_le_pow_left' (le _) _)).trans h₃

end w_arith.HeightTransfer_1
