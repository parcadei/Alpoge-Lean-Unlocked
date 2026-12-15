import P.HeightGrowthBoundsMono_M77963
import P.AffineRelationSystem_M57803
import P.ProjCompSmulAdd_M91536
import P.TrdegOfIndependentCoordinatePolynomial_M93026

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.SeparatingPolynomialData
open finite_scale_index finite_scale_index.L finite_scale_index.N.monodromy_comparison_condition Matrix K
open SiegelGeometry (real_matrix_of_int)
variable {D : IsHypersurfacePresentation} {R : ℕ} (s : HeightGrowthBounds D R) {w : complex_coordinate_condition D.n ℝ} {G : transform_compatible D.n ℤ}
def GermExpressionBound (R : ℕ) (G : transform_compatible D.n ℤ) (U : Submodule ℝ (complex_coordinate_condition D.n ℝ)) : Prop := (∀ i j, |G i j| ≤ R) ∧ ∀ x, x ∈ U ↔ ∃ v, real_matrix_of_int G *ᵥ v = x
def matrix_coordinate_support_condition (Q : transform_compatible D.n ℝ) (J : Set (Fin D.n)) (w : complex_coordinate_condition D.n ℝ) : Prop := (∀ i ∈ J, (Q *ᵥ w) i = 0) ∧
  (∀ z, (∀ i ∈ J, (Q *ᵥ z) i = 0) → ∀ v, ad D.L ℝ w *ᵥ v = (2 : ℝ) • v → ad D.L ℝ w *ᵥ ad D.L ℝ z *ᵥ v = (2 : ℝ) • ad D.L ℝ z *ᵥ v) ∧
  ∀ v a b c e, a = ad D.L ℝ w *ᵥ v - (2 : ℝ) • v → b = ad D.L ℝ w *ᵥ a + a → c = ad D.L ℝ w *ᵥ b - b →
    e = ad D.L ℝ w *ᵥ c + (2 : ℝ) • c → ad D.L ℝ w *ᵥ e = 0
def IsScaledOrthogonalProjection (Q : transform_compatible D.n ℝ) (J : Set (Fin D.n)) (π : transform_compatible D.n ℝ) : Prop := ∃ w, matrix_coordinate_support_condition Q J w ∧ πᵀ = π ∧
  (∀ x, ad D.L ℝ w *ᵥ π *ᵥ x = (2 : ℝ) • π *ᵥ x) ∧ ∀ x, ad D.L ℝ w *ᵥ x = (2 : ℝ) • x → π *ᵥ x = x
theorem countable_scaled_orthogonal_projections (Q : transform_compatible D.n ℝ) (J) : {π | IsScaledOrthogonalProjection Q J π}.Countable := by
  choose! w h using fun π (h : IsScaledOrthogonalProjection Q J π) => h
  let T := fun π => LinearMap.toContinuousLinearMap (ad D.L ℝ (w π)).mulVecLin
  have k : ∀ π π', IsScaledOrthogonalProjection Q J π → IsScaledOrthogonalProjection Q J π' → ‖T π - T π'‖ < 1 → π * π' = π' := fun π π' a b d => mulVec_injective (funext fun x =>
    (mulVec_mulVec _ _ _).symm.trans ((h π a).2.2.2 _ (eigenvector_relation_of_double d ((h π' b).1.2.1 _ (h π a).1.1) ((h π' b).2.2.1 x) ((h π a).1.2.2 _))))
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun π => Metric.ball (T π) 2⁻¹) (fun π a π' b n =>
    Metric.ball_disjoint_ball (le_of_not_gt fun d => n ?_)) (fun _ _ => Metric.isOpen_ball) fun _ _ => Metric.nonempty_ball.2 (by norm_num)
  rw [show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, dist_eq_norm] at d
  have := congrArg transpose (k π π' a b d)
  rwa [transpose_mul, (h π a).2.1, (h π' b).2.1, k π' π b a (norm_sub_rev (T π) _ ▸ d)] at this
theorem exists_intermediate_field_with_indep_generators {q : ℚ} (h : is_dependent_over_set R (q : ℝ)) : is_dependent_over_set R q := P.dependent_of_injective_map (Rat.castHom ℝ) h
theorem exists_bounded_projective_scaling (s : Sc) (n : ℕ) {q : ℚ} {j : ℕ} [MapComplexityBound ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by decide) : is_dependent_over_set (s.arithmetic_function_family_of_intertwining n) q := K.exists_uniform_bound_of_small_sq_integral (K := ℚ) (b := q) s n l ()
theorem exists_local_modular_solution {σ τ : Type} [Fintype σ] (B : ContainsSpecialLinear_1 R) (c : Fintype.card (Option σ) ≤ R) {M : τ → σ → ℚ} {g : τ → ℚ} (m : ∀ t s, is_dependent_over_set R (M t s))
    (h : ∀ t, is_dependent_over_set R (g t)) {z : σ → ℚ} (e : ∀ t, M t ⬝ᵥ z + g t = 0) : ∃ z', (∀ t, M t ⬝ᵥ z' + g t = 0) ∧ ∀ s, is_dependent_over_set (A 1 R) (z' s) := by
  have k : ∀ t (x : Option σ → ℚ), (fun o => ((o.elim (g t) (M t) : ℚ) : ℂ)) ⬝ᵥ (fun i => (x i : ℂ)) = 0 ↔
      g t * x none + M t ⬝ᵥ (fun i => x (some i)) = 0 := fun t x => by
    simp only [dotProduct, Fintype.sum_option, Option.elim]
    norm_cast
  obtain ⟨x, ⟨a, b⟩, d⟩ := (box_parametrization_principle.number_field_valuation_property_holds (Option σ) R (Set.range fun t o => ((o.elim (g t) (M t) : ℚ) : ℂ)) B c (by
    rintro _ ⟨t, rfl⟩ ⟨_ | o, _⟩
    exacts [P.dependent_map (Rat.castHom ℂ) (h t), P.dependent_map (Rat.castHom ℂ) (m t o)])).2 (.X none)
    ((MvPolynomial.totalDegree_X _).trans_le (le_trans (by decide) B))
    ⟨fun o => o.elim 1 z, Set.forall_mem_range.2 fun t => (k t _).2 (by simpa [add_comm] using e t), by simp⟩
  replace d : x none ≠ 0 := by simpa using d
  have i := fun o => Rat.coe_int_num_of_den_eq_one (b o).1
  have j : ∀ o, |(x o).num| ≤ A 1 R := fun o => by exact_mod_cast (i o).symm ▸ (b o).2
  refine ⟨(x none)⁻¹ • fun i => x (some i), fun t => ?_, fun s => IntermediateFieldArithmetic_1.dependent_of_bounded_fraction (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (Rat.num_ne_zero.2 d) (j none)
    (j (some s)) (by rw [i, i]; exact mul_inv_cancel_left₀ d _)⟩
  rw [dotProduct_smul, eq_neg_of_add_eq_zero_right ((k t x).1 (a _ ⟨t, rfl⟩)), smul_eq_mul]
  field_simp
  ring

open Complex Filter Topology
variable {m : ℕ} {y : complex_coordinate_condition D.n ℝ}
def bilinear_indexed_matrix (G : Fin m → transform_compatible D.n ℤ) (p : ℝ × complex_coordinate_condition D.n ℝ) : Prop := ∃ (x : complex_coordinate_condition D.n ℝ) (s : Fin m → complex_coordinate_condition D.n ℝ) (t : Fin m → ℝ),
  (x ∈ D.X ∧ ‖x‖ ≤ p.1) ∧ (∀ j, 0 ≤ t j ∧ ∀ i, |s j i| ≤ p.1) ∧ D.PeriodUniformization (I • block_mem_lie_algebra_iff (∑ j, t j • real_matrix_of_int (G j) *ᵥ s j)) x p.2 ∧
    ∀ (τ : Fin m × Fin D.n × Bool → ℝ) (v : Fin m × Fin D.n × Bool → complex_coordinate_condition D.n ℝ), (∀ k, 0 ≤ τ k ∧ ∀ i, |p.1 * (v k i - s k.1 i)| ≤ 1) →
      PairedRepresentationBounds D p.1 (∑ k, τ k • real_matrix_of_int (G k.1) *ᵥ v k)
def FiniteRelationWitnesses (R : ℕ) (G : Fin m → transform_compatible D.n ℤ) : Prop := m ≤ D.n ∧ ∃ w, LocalConjugateCompatibility D w ∧ (∃ G₀, GermExpressionBound R G₀ (N.A.ev w 2)) ∧ ∀ j, ∃ U ≤ N.A.ev w 2, GermExpressionBound R (G j) U
variable (D) in
def ZeroFreePolydisc (R : ℕ) (p : ℝ × complex_coordinate_condition D.n ℝ) : Prop := ∃ (m : ℕ) (G : Fin m → transform_compatible D.n ℤ), FiniteRelationWitnesses R G ∧ bilinear_indexed_matrix G p
theorem bilinear_indexed_matrix.up {G : Fin m → transform_compatible D.n ℤ} {ρ ρ' : ℝ} (h : bilinear_indexed_matrix G (ρ, y)) (l : ρ ≤ ρ') : bilinear_indexed_matrix G (ρ', y) :=
  let ⟨x, s, t, a, b, c, d⟩ := h
  ⟨x, s, t, ⟨a.1, a.2.trans l⟩, fun j => ⟨(b j).1, fun i => ((b j).2 i).trans l⟩, c, fun τ v k x m => (d τ v (fun j => ⟨(k j).1, fun i =>
    le_trans (by rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le_abs_of_nonneg ((norm_nonneg _).trans a.2) l) (abs_nonneg _))
      ((k j).2 i)⟩) x m).imp fun _ q => ⟨q.1, q.2.trans l⟩⟩
end PolynomialMethods.multivariate_polynomial_condition_29.SeparatingPolynomialData
