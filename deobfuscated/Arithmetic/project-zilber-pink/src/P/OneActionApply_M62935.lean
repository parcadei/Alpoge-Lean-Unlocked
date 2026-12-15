import Mathlib
import P.ProjectiveLineZeroCount_M74077
import P.TrdegOfIndependentCoordinatePolynomial_M92900
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}
theorem integral_matrix_mul (R : Type) [CommRing R] (γ δ : GermExpressionBound g) : integral_matrix_over_ring R (γ * δ) = integral_matrix_over_ring R γ * integral_matrix_over_ring R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem integral_matrix_one (R : Type) [CommRing R] : integral_matrix_over_ring R (1 : GermExpressionBound g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
def matrix_to_derivation_polynomial (R : Type) [Field R] (γ : GermExpressionBound g) : Module.End R (upper_half_plane_relation g R) :=
  LinearMap.mulRight R (integral_matrix_over_ring R γ⁻¹) ∘ₗ LinearMap.mulLeft R (integral_matrix_over_ring R γ)
theorem period_action_mul (R : Type) [CommRing R] (γ δ : GermExpressionBound g) (b : upper_half_plane_relation g R) : period_relation_action R γ (period_relation_action R δ b) = period_relation_action R (γ * δ) b := by
  simp only [period_relation_action, _root_.mul_inv_rev, integral_matrix_mul, Matrix.mul_assoc]
theorem one_action_apply_2 (R : Type) [CommRing R] (b : upper_half_plane_relation g R) : period_relation_action R 1 b = b := by
  simp only [period_relation_action, inv_one, integral_matrix_one, Matrix.one_mul, Matrix.mul_one]
theorem period_action_map_mul (R : Type) [CommRing R] (γ : GermExpressionBound g) (a b : upper_half_plane_relation g R) : period_relation_action R γ (a * b) = period_relation_action R γ a * period_relation_action R γ b := by
  simp only [period_relation_action, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (integral_matrix_over_ring R γ⁻¹), ← integral_matrix_mul, inv_mul_cancel, integral_matrix_one, Matrix.one_mul]
theorem integral_matrix_rat_cast (γ : GermExpressionBound g) : (integral_matrix_over_ring ℚ γ).map (Rat.castHom ℝ) = integral_matrix_over_ring ℝ γ := by
  ext i j
  simp [integral_matrix_over_ring]
theorem period_action_rat_cast (γ : GermExpressionBound g) (b : upper_half_plane_relation g ℚ) : (period_relation_action ℚ γ b).map (Rat.castHom ℝ) = period_relation_action ℝ γ (b.map (Rat.castHom ℝ)) := by
  simp only [period_relation_action, Matrix.map_mul, integral_matrix_rat_cast]

theorem analytic_coordinate_polynomial_condition : analytic_relation_condition_6 := by
  intro derivation_coordinate_eq_sum tensor_valuation_bound analytic_extension_condition_73 a3 eq_zero_of_mem_kernel G d e _ _ h S Γ hcov hconn g X 𝔫 hn
  constructor
  · have hle : ∀ a ∈ exists_uniform_witnesses (𝔫 : Set (upper_half_plane_relation g ℚ)), a ∈ 𝔫 := fun a ha => Submodule.span_le (p := 𝔫.toSubmodule) |>.2 (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact 𝔫.lie_mem hx hy) ha
    let 𝔡 : Lie g := { exists_uniform_witnesses (𝔫 : Set (upper_half_plane_relation g ℚ)) with
      lie_mem' := fun hx hy => Submodule.subset_span ⟨_, hle _ hx, _, hle _ hy, rfl⟩ }
    obtain ⟨p, hp⟩ := hconn.nonempty
    refine eq_zero_of_mem_kernel G d e h S Γ hcov hconn g X 𝔫 hn p hp 𝔡 ((a3 g _ _ (derivation_coordinate_eq_sum g _ (X.ana_103 p hp).2).2.1 ((analytic_extension_condition_73 g 𝔫).2 hn.sp)
      (analytic_extension_condition_73 g 𝔫).1 (hn.normal _ ⟨p, hp, rfl⟩)).trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * y - y * x ∈ real_span_of_rational_matrices (𝔡 : Set (upper_half_plane_relation g ℚ))
    clear hp hn
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        refine Submodule.subset_span ⟨a * b - b * a, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
        ext i j
        simp [Matrix.mul_apply]
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
      | smul t y _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add x z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
    | smul t x _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
  · intro γ
    let 𝔪 : Lie g := { 𝔫.toSubmodule.comap (matrix_to_derivation_polynomial ℚ (X.π γ)) with
      lie_mem' := fun {x y} hx hy => by
        show matrix_to_derivation_polynomial ℚ (X.π γ) (x * y - y * x) ∈ 𝔫
        rw [map_sub]
        show period_relation_action ℚ _ _ - period_relation_action ℚ _ _ ∈ 𝔫
        rw [period_action_map_mul, period_action_map_mul]
        exact 𝔫.lie_mem hx hy }
    refine hn.least 𝔪 ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := Submodule.span_le (p := (real_span_of_rational_matrices 𝔪).comap (matrix_to_derivation_polynomial ℝ (X.π γ)⁻¹)) |>.2 (by
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨period_relation_action ℚ (X.π γ)⁻¹ a, ?_, period_action_rat_cast _ a⟩
      show period_relation_action ℚ _ _ ∈ 𝔫
      rwa [period_action_mul, mul_inv_cancel, one_action_apply_2])
      (hn.diff _ ⟨_, hcov.der_100 γ.1 γ.2 p hp, rfl⟩ _ ⟨_, hcov.der_100 γ.1 γ.2 q hq, rfl⟩)
    rw [Submodule.mem_comap, map_sub] at h1
    have h2 : ∀ p ∈ S, matrix_to_derivation_polynomial ℝ (X.π γ)⁻¹ (lift_paired_indices (X.pr (act_on_analytic_coordinates γ.1 p.2.1))) = lift_paired_indices (X.pr p.2.1) := fun p hp => by
      show period_relation_action ℝ _ _ = _
      rw [X.modular_action_equivariance γ p hp, ((tensor_valuation_bound g).2.2 _).2 _ (X.ana_103 p hp).2, period_action_mul, inv_mul_cancel, one_action_apply_2]
    rw [← h2 p hp, ← h2 q hq]
    exact h1

theorem analytic_matrix_polynomial_condition : analytic_substitution_condition := by
  intro wed_100 ht scaled_product_le_scaled_sq G d e _ _ h S Γ hcov hconn g X p _ _ R q hq q' hq'
  obtain ⟨maximal_valuation_difference, h1, h_loc_21736⟩ := (wed_100 g).2
  obtain ⟨Z, hρ, hd⟩ := ((ht g p Unit R).1 maximal_valuation_difference).1
  obtain ⟨Z', h_loc_17569, hd', -⟩ := (ht g _ (p ⊕ Unit) Z).2
  have h_loc_11788 : ∀ (K : Type) [CommRing K] (A B : Matrix (p ⊕ Unit) (p ⊕ Unit) K),
      (blockDiagonal fun _ : p ⊕ Unit => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => Z.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, Z'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (Z'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, h_loc_17569, h_loc_11788, map_mul]
  have key := scaled_product_le_scaled_sq G d e h S Γ hcov hconn g X _ Z' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  let Φ : ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) →ₗ[ℝ] Matrix p p ℝ :=
    { toFun := fun t => (of fun i j => t (.inl i, .inl j)) - t (.inr (), .inr ()) • 1
      map_add' := fun t t' => by ext i j; simp; ring
      map_smul' := fun c t => by ext i j; simp; ring }
  set A := Submodule.span ℝ (Set.range fun γ : Γ => projective_line_zero_count (R.ρ (X.π γ)) - 1) with hA
  let ι : ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) →ₗ[ℤ] ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) :=
    (Int.castAddHom ℝ).toIntLinearMap.compLeft _
  have h2 := Submodule.span_le (p := A.comap Φ) |>.2 (by
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.span_le (p := ((A.comap Φ).restrictScalars ℤ).comap ι) |>.2 ?_ hb
    rintro _ ⟨γ, rfl⟩
    refine Submodule.subset_span ⟨γ, ?_⟩
    ext i j
    simp [Φ, ι, hρ, h1, projective_line_zero_count]) key
  have h3 : (fun x : (p ⊕ Unit) × (p ⊕ Unit) => ((Z.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h3, hd', h_loc_11788, mul_one, hd, h_loc_21736] at h2
  convert h2 using 1
  ext i j
  simp [Φ]

theorem integral_action_difference_bound {Γ : Type} [Group Γ] (π : Γ →* GermExpressionBound g) (R : Type) [Field R] (a : upper_half_plane_relation g R) : germ_action_condition π R a ↔
    (a, LieAlgebra.ad R _ a) ∈ Submodule.span R (Set.range fun γ => (integral_matrix_over_ring R (π γ), matrix_to_derivation_polynomial R (π γ)) - 1) := by
  have h : ∀ (s : Finset Γ) (t : Γ → R), (a, LieAlgebra.ad R _ a) = ∑ γ ∈ s, t γ • ((integral_matrix_over_ring R (π γ), matrix_to_derivation_polynomial R (π γ)) - 1) ↔
      a = ∑ γ ∈ s, t γ • (integral_matrix_over_ring R (π γ) - 1) ∧ ∀ b, a * b - b * a = ∑ γ ∈ s, t γ • (period_relation_action R (π γ) b - b) := fun s t => by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, LinearMap.ext_iff]
    simp only [LinearMap.sum_apply]
    rfl
  refine ⟨fun ⟨s, t, h1⟩ => (h s t).2 h1 ▸ sum_mem fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩),
    fun h1 => ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  exact ⟨c.support, c, (h _ _).1 hc.symm⟩

theorem analytic_submodule_polynomial_condition : analytic_system_condition := by
  intro eventually_det_norm_controls_sum wed_100 ht finite_differential_condition_8 h_arg_10732 G d e _ _ h S Γ hcov hconn g X
  obtain ⟨R, hρ, hd⟩ := eventually_det_norm_controls_sum g
  obtain ⟨V, hV, hV', -⟩ := (wed_100 g).1
  obtain ⟨Z, int_109, hZ'⟩ := ((ht g _ _ V).1 R).1
  have h_loc_576 : ∀ γ (x y : coordinate_linear_map_2 g × coordinate_linear_map_2 g), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : coordinate_linear_map_2 g × coordinate_linear_map_2 g => (single y.1 y.2 1 : upper_half_plane_relation g ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have h_le_7878 : ∀ γ (b : upper_half_plane_relation g ℝ) i j, (projective_line_zero_count (R.ρ γ) *ᵥ fun e => b e.1 e.2) (i, j) = period_relation_action ℝ γ b i j := fun γ b i j => by
    simp only [projective_line_zero_count, mulVec, dotProduct, period_relation_action, integral_matrix_over_ring, h_loc_576, Matrix.mul_apply, map_apply, Int.cast_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∀ q ∈ S, ∀ q' ∈ S, germ_action_condition X.π ℝ (lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1)) := fun q hq q' hq' => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h_arg_10732 G d e h S Γ hcov hconn g X _ Z q hq q' hq')
    rw [hZ', hV', Finsupp.sum] at hc
    refine ⟨c.support, c, ?_, fun b => ?_⟩
    · ext i j
      have := congrFun (congrFun hc (.inl i)) (.inl j)
      simpa [Matrix.sum_apply, int_109, hV, projective_line_zero_count, integral_matrix_over_ring, one_apply] using this.symm
    · have h2 : R.mal_100 (lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1)) = ∑ γ ∈ c.support, c γ • (projective_line_zero_count (R.ρ (X.π γ)) - 1) := by
        ext i j
        have := congrFun (congrFun hc (.inr i)) (.inr j)
        simpa [Matrix.sum_apply, int_109, projective_line_zero_count, one_apply] using this.symm
      ext i j
      rw [← congrFun (hd _ b) (i, j), h2, sum_mulVec]
      simp only [Finset.sum_apply, Matrix.sum_apply, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
        h_le_7878, Matrix.smul_apply, Matrix.sub_apply]
  refine ⟨h1, fun 𝔫 hn a ha => (integral_action_difference_bound _ _ _).2 ?_⟩
  set I := Submodule.span ℚ (Set.range fun γ : Γ => (integral_matrix_over_ring ℚ (X.π γ), matrix_to_derivation_polynomial ℚ (X.π γ)) - 1) with hI
  have hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun x hx y hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [hI, Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩
    have h2 : (integral_matrix_over_ring ℚ (X.π (γ * δ)), matrix_to_derivation_polynomial ℚ (X.π (γ * δ))) =
        (integral_matrix_over_ring ℚ (X.π γ), matrix_to_derivation_polynomial ℚ (X.π γ)) * (integral_matrix_over_ring ℚ (X.π δ), matrix_to_derivation_polynomial ℚ (X.π δ)) := by
      rw [map_mul]
      exact Prod.ext (integral_matrix_mul _ _ _) (LinearMap.ext fun b => (period_action_mul ℚ _ _ b).symm)
    have h3 := I.sub_mem (I.sub_mem (Submodule.subset_span ⟨γ * δ, rfl⟩) (Submodule.subset_span ⟨γ, rfl⟩))
      (Submodule.subset_span ⟨δ, rfl⟩)
    beta_reduce at h3 ⊢
    rw [h2] at h3
    have h4 : ∀ u w : upper_half_plane_relation g ℚ × Module.End ℚ (upper_half_plane_relation g ℚ), (u - 1) * (w - 1) = u * w - 1 - (u - 1) - (w - 1) :=
      fun u w => by noncomm_ring
    rw [h4]
    exact h3
  let 𝔪 : Lie g := { I.comap (LinearMap.id.prod (LieAlgebra.ad ℚ (upper_half_plane_relation g ℚ)).toLinearMap) with
    lie_mem' := fun {x y} hx hy => by
      show (⁅x, y⁆, LieAlgebra.ad ℚ _ ⁅x, y⁆) ∈ I
      rw [LieHom.map_lie]
      exact I.sub_mem (hmul _ hx _ hy) (hmul _ hy _ hx) }
  refine hn.least 𝔪 ?_ ha
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  refine (finite_differential_condition_8 g _ _).2 fun l => Submodule.subset_span ((integral_action_difference_bound _ _ (Matrix.map _ l)).1 ?_)
  obtain ⟨s, t, h2, h3⟩ := h1 q hq q' hq'
  have hl : ∀ (x : ℝ) (y : ℚ), l (x * y) = l x * y := fun x y => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hs : ∀ F : Γ → upper_half_plane_relation g ℚ, (∑ γ ∈ s, t γ • (F γ).map (Rat.castHom ℝ)).map l = ∑ γ ∈ s, l (t γ) • F γ := fun F => by
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Rat.coe_castHom, hl]
  have hsub : ∀ A B : upper_half_plane_relation g ℚ, (A - B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) - B.map (Rat.castHom ℝ) :=
    fun A B => by ext i j; simp
  beta_reduce
  generalize lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1) = a at h2 h3
  clear * - hl hs hsub h2 h3
  refine ⟨s, fun γ => l (t γ), ?_, fun b => ?_⟩
  · rw [← hs, h2]
    simp only [hsub, integral_matrix_rat_cast, Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))]
  · rw [← hs]
    simp only [hsub, period_action_rat_cast]
    rw [← h3]
    ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, Rat.coe_castHom, mul_comm ((b i _ : ℚ) : ℝ),
      hl, mul_comm (b i _)]

end is_admissible_matrix.holds_for_admissible_forms
