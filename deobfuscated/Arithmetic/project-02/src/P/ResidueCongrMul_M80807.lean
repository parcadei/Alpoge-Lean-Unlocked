import P.PackingPolynomialRelation_M55273

noncomputable section

open Set w_arith.V.SchemeSetting_1

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open DenseRationalPlaceSystem
open Hyperbolic_1 (exists_bounded_radical_certificate Dominates_1)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem nonempty_projective_image_criterion_1 {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (ProjectiveImageCriterion k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem mem_of_integral_fraction (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def exists_bounded_commuting_matrix {d n : ℕ} {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) (t : Fin 3 → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Fin 3 → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.compact_chart_density_gluing b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.compact_chart_density_gluing b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem auxiliary_bounds_and_entries_mem {d n : ℕ} {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) (t : Fin 3 → K) (R : Subalgebra k K)
    (h : ∀ i, exists_bounded_commuting_matrix A t i ∈ R) : A.AuxiliarySizeBounds R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem residue_congr_mul (φ : TorusCoordinateRealization R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [TorusCoordinateRealization.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem valuation_bound_of_curve_expansion (φ : TorusCoordinateRealization R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [TorusCoordinateRealization.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem val_100 (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  simp only [TorusCoordinateRealization.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem specialization_bound_of_alg_size (φ : TorusCoordinateRealization R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := residue_congr_mul φ hs hs'
  rw [mul_inv_cancel₀ h0, val_100, h, zero_mul] at this
  exact one_ne_zero this

private theorem bounded_reduction_radical_certificate {d : ℕ} {y : Fin (d + 2) → K} (hy1 : y 1 = 1) (φ : TorusCoordinateRealization R) : 1 ≤ exists_bounded_radical_certificate (φ.exi_110 y) := by
  have h := Finset.single_le_sum (f := fun a => ‖φ.exi_110 y a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ 1)
  show 1 ≤ ∑ a, ‖φ.exi_110 y a‖ ^ 2
  simpa [TorusCoordinateRealization.exi_110, hy1, val_100] using h

end Points

private theorem reconstruction_bound_of_dominance [Algebra k ℂ] {n d : ℕ} {y : Fin (d + 2) → K} (A : PolynomialReconstructionConditions k y (n + 1))
    {R : Subalgebra k K} (hR : MultiplicativeMajorantFamily R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K} {e : ℕ} (hs : s ∈ R)
    (hdom : ∀ i, Dominates_1 k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : TorusCoordinateRealization R, ‖φ.val s‖ ^ 2 * (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) ≤ C * exists_bounded_radical_certificate (φ.exi_110 y) ^ e := by
  choose B hB using fun i : Fin (n + 2) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have weierstrass_root_parameters : exists_bounded_radical_certificate (φ.exi_110 fun a => y a ^ e) ≤ (d + 2) * exists_bounded_radical_certificate (φ.exi_110 y) ^ e := by
    calc exists_bounded_radical_certificate (φ.exi_110 fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, valuation_bound_of_curve_expansion φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), exists_bounded_radical_certificate (φ.exi_110 y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.exi_110 y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * exists_bounded_radical_certificate (φ.exi_110 y) ^ e := by simp
  have hN : 0 ≤ exists_bounded_radical_certificate (φ.exi_110 fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + exists_bounded_radical_certificate (φ.exi_110 A.coordinate_derivation)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [residue_congr_mul φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, val_100, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * exists_bounded_radical_certificate (φ.exi_110 fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * exists_bounded_radical_certificate (φ.exi_110 fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * exists_bounded_radical_certificate (φ.exi_110 y) ^ e) :=
        mul_le_mul_of_nonneg_left weierstrass_root_parameters (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * exists_bounded_radical_certificate (φ.exi_110 y) ^ e := by ring

private theorem torus_coordinate_boundary_estimate [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : BoundaryClosedFlags (TorusCoordinateRealization R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = TorusCoordinateRealization.exi_110 ξ) (orbit_height : U.is_differentiable_function (TorusCoordinateRealization.val s))
    (eva_108 : U.Ω.Nonempty) (hs : ∀ φ : TorusCoordinateRealization R, φ.val s ≠ 0) (hy : ∀ φ : TorusCoordinateRealization R, 1 ≤ exists_bounded_radical_certificate (φ.exi_110 y))
    (hC : ∀ φ : TorusCoordinateRealization R, ‖φ.val s‖ ^ 2 * (1 + exists_bounded_radical_certificate (φ.exi_110 ξ)) ≤ C * exists_bounded_radical_certificate (φ.exi_110 y) ^ e) :
    U.EffectiveForm_1 ((e : ℝ) • exists_bounded_degree_map (TorusCoordinateRealization.exi_110 y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (TorusCoordinateRealization.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (orbit_height.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < exists_bounded_radical_certificate (TorusCoordinateRealization.exi_110 y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + exists_bounded_radical_certificate (U.p x) := by
      have : 0 ≤ exists_bounded_radical_certificate (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • exists_bounded_degree_map (TorusCoordinateRealization.exi_110 y) - U.α) : TorusCoordinateRealization R → ℝ) x) =
        exists_bounded_radical_certificate (TorusCoordinateRealization.exi_110 y x) ^ e / (1 + exists_bounded_radical_certificate (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exists_bounded_degree_map, BoundaryClosedFlags.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := eva_108
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

theorem valuation_continuity_extension : continuous_valuation_extension_condition := by
  intro h_loc_4808 h_loc_19222 h_arg_10890 contains_special_linear_2 h_loc_19247 h_arg_1374 h_arg_10080 h_arg_3709 h_arg_2586 formHeight_1 h_loc_24501 h_loc_23090 hPos k K _ _ _ _ n d D y hinj hy0
    hy1 hfin j
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((h_loc_4808 k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0, fun a => ?_⟩⟩
    have hy : y a ∈ O := mem_of_integral_fraction O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [derivation_height, Matrix.det_isEmpty] using pow_le_one' (O.valuation_le_one ⟨y a, hy⟩) j
  | succ n =>
    have trace_bound_of_entry_bounds : HasTrdeg_1 k K (n + 1) := ⟨_, hb⟩
    have h_loc_3054 : Nonempty (ProjectiveImageCriterion k K) := nonempty_projective_image_criterion_1 y
    obtain ⟨A⟩ := h_loc_19222 k K (n + 1) d y h_loc_3054 trace_bound_of_entry_bounds hinj hy0 hy1
    obtain ⟨extend_rational_matrix_algebra, h_loc_5200⟩ := ((h_loc_4808 k K (n + 1)).2 A.D).1 (d + 2) y halg
    have h_loc_2086 : exists_section_derivative_matrix A.D (y ∘ extend_rational_matrix_algebra) ≠ 0 := (((h_loc_4808 k K (n + 1)).2 A.D).2.1 trace_bound_of_entry_bounds _).1 h_loc_5200
    obtain ⟨c, hc⟩ := h_arg_10890 k K (n + 1) (d + 2) y A hinj
    obtain ⟨s, e, hs, hdom⟩ := contains_special_linear_2 k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    obtain ⟨R, U, hU, hu⟩ := h_arg_1374 k K _ (n + 1) A.coordinate_derivation A.D (exists_bounded_commuting_matrix A ![(exists_section_derivative_matrix A.D (y ∘ extend_rational_matrix_algebra))⁻¹, s, s⁻¹]) h_loc_3054
      A.basis A.dual
    obtain ⟨h_loc_8030, ht⟩ := auxiliary_bounds_and_entries_mem A _ R hu
    have hyR : ∀ a, y a ∈ R := fun a => (h_loc_8030.2.1 a).1
    have h_loc_16461 := h_arg_2586 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_loc_8030 hU
    obtain ⟨N, map_polynomial_family_comp, T, hcov, hdisc⟩ := h_arg_3709 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_loc_8030 hU
    have h_loc_23792 := h_loc_23090 (n + 1) d N c (TorusCoordinateRealization R) U (TorusCoordinateRealization.exi_110 y) (A.weighted_norm_mul_le U c) T _ _ hU.matrix_bound_of_analytic_bound h_loc_16461.1
      (h_loc_16461.2 N map_polynomial_family_comp T hcov hdisc)
    have hindep := (h_arg_10080 k K (n + 1) R U A.coordinate_derivation (y ∘ extend_rational_matrix_algebra) A.D hU (fun i => hyR _) h_loc_2086 (ht 0)).1
    have hpos := hPos n d (TorusCoordinateRealization R) U (TorusCoordinateRealization.exi_110 y) (A.weighted_norm_mul_le U c) extend_rational_matrix_algebra hU.matrix_bound_of_analytic_bound hU.zero_set_constant_of_card_const.isOpen h_loc_16461.1 hindep h_loc_23792
    obtain ⟨C, hC⟩ := reconstruction_bound_of_dominance A hU.absolute_value_extension_estimate hyR h_loc_8030.1 (ht 1) hdom
    have h_loc_15676 : U.EffectiveForm_1 ((e : ℝ) • exists_bounded_degree_map (TorusCoordinateRealization.exi_110 y) - U.α) :=
      torus_coordinate_boundary_estimate U A.coordinate_derivation y hU.proj (hU.germ_control_of_bounded_norm s (ht 1)) hU.matrix_bound_of_analytic_bound.2.nonempty
        (fun φ => specialization_bound_of_alg_size φ (ht 1) (ht 2) hs) (bounded_reduction_radical_certificate hy1) hC
    obtain ⟨h, hh, eva_108⟩ := h_loc_24501 (n + 1) d e (TorusCoordinateRealization R) U (TorusCoordinateRealization.exi_110 y) (A.weighted_norm_mul_le U c) extend_rational_matrix_algebra hU.matrix_bound_of_analytic_bound h_loc_16461.1 hindep h_loc_23792
      hpos h_loc_15676 j
    have hcast : ((j + (n + 1) + 3 : ℕ) : ℝ) = (j : ℝ) + ((n + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    obtain ⟨f, hf, complex_function_pairing⟩ := formHeight_1 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_loc_8030 hU (j + (n + 1) + 3) j
      ⟨h, by rw [hcast]; exact hh, eva_108⟩
    obtain ⟨cc, hcc, hlv⟩ := ((h_loc_4808 k K (n + 1)).2 A.D).2.2 D
    refine ⟨f * cc ^ (j + (n + 1) + 3), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := h_loc_19247 k K (n + 1) d y (A.ring exi_122 : Set K) (A.z exi_122) (A.a exi_122) A.D O hy0 (A.exists_chart_for_parameter_fiber exi_122).2
      (fun x hx => analytic_polynomial_condition_of_special_linear x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    have wed_100 : O.valuation (A.integral_polynomial_coefficient exi_122) = O.valuation (derivation_height A.D u) := hu2.symm
    calc O.valuation (y a ^ j * (f * cc ^ (j + (n + 1) + 3)))
        = O.valuation (y a ^ j * f) * O.valuation cc ^ (j + (n + 1) + 3) := by rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (A.integral_polynomial_coefficient exi_122) ^ (j + (n + 1) + 3) * O.valuation cc ^ (j + (n + 1) + 3) :=
        mul_le_mul_left (complex_function_pairing O exi_122 analytic_polynomial_condition_of_special_linear a) _
      _ = O.valuation (derivation_height D u) ^ (j + (n + 1) + 3) := by rw [hlv u, wed_100, map_mul, mul_pow, mul_comm]

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
