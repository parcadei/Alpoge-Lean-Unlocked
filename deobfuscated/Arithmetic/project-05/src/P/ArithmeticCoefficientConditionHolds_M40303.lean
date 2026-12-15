module
public import P.ProjectiveImageCriterion_M60333

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover
open AbcStatement_1 NumberField Height Real Module

def field_point_of_algebra_hom {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) : FieldValuedPoint K F where
  A := A.toSubring
  φ :=
    { toFun := fun y => φ ⟨y.1, y.2⟩
      map_one' := by first | exact map_one φ | (convert map_one φ using 2)
      map_mul' := fun y y' => by first | exact map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2)
      map_zero' := by first | exact map_zero φ | (convert map_zero φ using 2)
      map_add' := fun y y' => by first | exact map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2) }

theorem extension_apply_of_mem_1 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) {y : K} (hy : y ∈ A) : (field_point_of_algebra_hom φ).val y = φ ⟨y, hy⟩ := by
  unfold FieldValuedPoint.val
  split_ifs with h
  · rfl
  · exact absurd hy h

theorem arithmetic_coefficient_condition_holds_1 : arithmetic_coefficient_condition_7 := by
  intro hcover hbounds h_loc_11782 h_loc_18314 𝒟 err frame P m k N f hf eq_zero_of_rat_mul_integral ε hε
  classical
  obtain ⟨local_orbit_comparison⟩ := hcover P m k N f hf
  obtain ⟨n, R, u, G, hR, hu, blo_104, hb⟩ := hbounds P m k N f eq_zero_of_rat_mul_integral local_orbit_comparison
  have hε' : 0 < ε / (m + 1) := by positivity
  obtain ⟨G', hG'⟩ := frame P (Fin n) u hu blo_104 (ε / (m + 1)) hε'
  let t : Finset P.K := Finset.univ.image P.x ∪ Finset.univ.image f ∪ G ∪ G'
  let U : P.CoordinateSubalgebra f :=
    { A := Algebra.adjoin ℚ (t : Set P.K)
      fg := ⟨t, rfl⟩
      coordinate_mem_linear_filtration := fun i => Algebra.subset_adjoin (by simp [t])
      coeff_mem_ring := fun i => Algebra.subset_adjoin (by simp [t]) }
  refine ⟨U, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG' d hd
  refine ⟨C, (m + 2) * Real.log R, ?_⟩
  intro F _ _ hF φ
  let z : FieldValuedPoint P.K F := field_point_of_algebra_hom φ
  have com_102 : ∀ (y : P.K) (hy : y ∈ U.A), z.val y = φ ⟨y, hy⟩ := fun y hy => extension_apply_of_mem_1 φ hy
  have h_analytic_18 : ∀ y ∈ t, y ∈ z.A := fun y hy =>
    (Algebra.subset_adjoin (Finset.mem_coe.2 hy) : y ∈ Algebra.adjoin ℚ (t : Set P.K))
  have hG : ∀ g ∈ G, g ∈ z.A := fun g hg => h_analytic_18 g (by simp [t, hg])
  have h_mem_227 : ∀ g ∈ G', g ∈ z.A := fun g hg => h_analytic_18 g (by simp [t, hg])
  have hQ : ∀ q : ℚ, (q : P.K) ∈ z.A := fun q => by
    first
      | exact (U.A.algebraMap_mem q : _)
      | simpa using U.A.algebraMap_mem q
      | exact (by simpa [h_arg_7998] using U.A.algebraMap_mem q : (q : P.K) ∈ U.A)
  obtain ⟨hy0, h_loc_7022, h_loc_19454, hg, local_derivative, h_arg_5162, hloc⟩ := hb F z hG
  have hfin := (h_loc_18314 P F (fun b => z.val (P.x b))).2.2 hg
  have trace_bound_of_entry_bounds := (h_loc_18314 P F (fun b => z.val (P.x b))).1
  have hx0 : (fun b => z.val (P.x b)) ≠ 0 := by
    intro h
    have h0 : z.val (P.x 0) = 0 := congrFun h 0
    have h1 : (⟨P.x 0, U.coordinate_mem_linear_filtration 0⟩ : U.A) = 1 := Subtype.ext P.x_zero
    rw [com_102 _ (U.coordinate_mem_linear_filtration 0), h1, map_one] at h0
    exact one_ne_zero h0
  have hsum := h_loc_11782 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i))
    (fun b => z.val (P.x b)) (fun a => z.val (P.der_117 (u a))) (fun a i => z.val (u a i))
    (finite_place_point_condition_1 P fun b => z.val (P.x b)) local_derivative h_arg_5162 hR hy0 hx0 h_loc_7022 h_loc_19454 hfin hloc
  have hframe : ∀ l : Fin m, adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i))
      (local_derivative l) (h_arg_5162 l) ≤ ε / (m + 1) * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|) :=
    fun l => hC F hF z h_mem_227 hQ (local_derivative l) (h_arg_5162 l)
  have hS : ∑ l : Fin m, adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i))
      (local_derivative l) (h_arg_5162 l) ≤ m * (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
        err C (Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
          err C (Real.log |(discr F : ℝ)|)) := Finset.sum_le_sum fun l _ => hframe l
      _ = _ := by
        first
          | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
          | (simp; ring)
  have hH : 0 ≤ logHeight (fun i => z.val (P.x i)) := by
    first
      | exact logHeight_nonneg _
      | exact Real.log_nonneg (one_le_mulHeight _)
      | (unfold logHeight; positivity)
  have hm : (m : ℝ) * (ε / (m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h_loc_17746 : (m : ℝ) * (ε / (m + 1)) * logHeight (fun i => z.val (P.x i)) ≤
      ε * logHeight (fun i => z.val (P.x i)) := mul_le_mul_of_nonneg_right hm hH
  have hD : (0 : ℝ) < d := by
    rw [← hF]
    first
      | exact_mod_cast Module.finrank_pos
      | exact_mod_cast FiniteDimensional.finrank_pos
  have has_matrix_derivative_at_ratio : (d : ℝ) ≠ 0 := hD.ne'
  rw [hF] at trace_bound_of_entry_bounds hsum
  have specialize_coefficients : logHeight (fun i => φ ⟨f i, U.coeff_mem_ring i⟩) = logHeight (fun i => z.val (f i)) := by
    congr 1; funext i; exact (com_102 _ _).symm
  have ex : logHeight (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) = logHeight (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (com_102 _ _).symm
  have exists_unique_adic_variable_lift : P.projective_height_1 (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) = P.projective_height_1 (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (com_102 _ _).symm
  show logHeight (fun i => φ ⟨f i, U.coeff_mem_ring i⟩) / d ≤ m * P.projective_height_1 (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) +
    (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) / d) +
      (m * (err C (Real.log |(discr F : ℝ)|) / d) + (m + 2) * Real.log R)
  rw [specialize_coefficients, ex, exists_unique_adic_variable_lift, trace_bound_of_entry_bounds, div_le_iff₀ hD]
  calc _ ≤ (m : ℝ) * (∑ᶠ (w) (_ : finite_place_point_condition_1 P (fun b => z.val (P.x b)) w), log_residue_norm w) +
        (k + ε) * logHeight (fun i => z.val (P.x i)) + m * err C (Real.log |(discr F : ℝ)|) +
        (m + 2) * Real.log R * d := by linear_combination hsum + hS + h_loc_17746
    _ = _ := by
      first
        | (field_simp; ring)
        | field_simp
        | (rw [eq_comm]; field_simp; ring)

end w_arith.V.AffineRatioCover
