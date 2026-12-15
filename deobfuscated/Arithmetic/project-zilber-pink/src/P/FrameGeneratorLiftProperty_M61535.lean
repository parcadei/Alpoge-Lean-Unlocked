import Mathlib
import P.BlockDiagonalAdjoint_M76958
import P.EvalWeightedHomogeneousScale_M03660
import P.SpecialLocusHeightBound_M36621
import P.FinCastInjective_M15430
import P.EvalSmulOfHomogeneousTernary_M63596
import P.ExistsSiegelCombinationMatrix_M45261
import P.ClosedSubsetCone_M43028
import P.ScaledCorrectionsMemValuationSubringHo_M58798
import P.SiegelZilberPinkHeightBound_M91952
import P.ExistsPolynomialOverSubfield_M31530
import P.EvalSmulOfHomogeneousTernary_M77357

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.U.Pol_101
open finite_scale_index MvPolynomial Function

section
variable {D E : finite_scale_index.IsHypersurfacePresentation} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def indexed_coordinate_map_1 (i : Fin j) (z : complex_coordinate_condition E.n ℝ) : complex_coordinate_condition D.n ℝ := fun a => z (e (i, a))

theorem block_adjoint_coordinates (z : complex_coordinate_condition E.n ℝ) : PolynomialMethods.U.block_diagonal_adjoint e (fun i => indexed_coordinate_map_1 e i z) = z := by
  funext k
  simp [PolynomialMethods.U.block_diagonal_adjoint, indexed_coordinate_map_1]

theorem block_diagonal_coordinate_apply (p : Fin j → complex_coordinate_condition D.n ℝ) (i : Fin j) : indexed_coordinate_map_1 e i (PolynomialMethods.U.block_diagonal_adjoint e p) = p i := by
  funext a
  simp [PolynomialMethods.U.block_diagonal_adjoint, indexed_coordinate_map_1]

theorem frame_generator_lift_property (exists_uniform_valuation_bound_of_is_algebraic : PolynomialMethods.U.TupleClosureAxioms e) (z : complex_coordinate_condition E.n ℝ) : z ∈ E.X ↔ ∀ i, indexed_coordinate_map_1 e i z ∈ D.X := by
  conv_lhs => rw [← block_adjoint_coordinates e z]
  exact exists_uniform_valuation_bound_of_is_algebraic.2.1 _

theorem prod_mul_prod_swap_update {κ : Type} (f : Fin j → κ → ℂ) (c d : Fin j → κ) (i : Fin j) :
    (∏ l, f l (c l)) * ∏ l, f l (d l) = (∏ l, f l (update c i (d i) l)) * ∏ l, f l (update d i (c i) l) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h
    simp [mul_comm]
  · simp [update_of_ne h]

theorem projective_image_of_tuple_closure (exists_uniform_valuation_bound_of_is_algebraic : PolynomialMethods.U.TupleClosureAxioms e) {κ : Type} [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (m : SiegelGeometry.F.ProjectiveImageCriterion D.X θ 𝒯) : ∃ h_arg_14064 : Finset (Finset (Fin j → κ)), SiegelGeometry.F.ProjectiveImageCriterion E.X (PolynomialMethods.U.exists_combined_theta_data e θ) h_arg_14064 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, ?_, ?_, ?_⟩
  · intro z hz h0
    have h := (frame_generator_lift_property e exists_uniform_valuation_bound_of_is_algebraic z).1 hz
    have hc : ∀ i, ∃ t, θ (indexed_coordinate_map_1 e i z) t ≠ 0 := fun i => Function.ne_iff.1 (m.ne _ (h i))
    choose c hc using hc
    have h1 : (∏ i, θ (indexed_coordinate_map_1 e i z) (c i)) = 0 := congrFun h0 c
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) h1
  · intro z hz
    have h := (frame_generator_lift_property e exists_uniform_valuation_bound_of_is_algebraic z).1 hz
    choose T hT hT' using fun i => m.exists_bounded_eliminant_of_invariant_family _ (h i)
    refine ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, ?_⟩
    refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
    show (∏ i, θ (indexed_coordinate_map_1 e i z) (c i)) ≠ 0
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)
  · rintro x hx0 ⟨T', h_loc_5998, h_loc_23203⟩ hrel
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h_loc_5998
    have hT := Fintype.mem_piFinset.1 hT
    obtain ⟨c0, hc0, h_loc_15538⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧
        ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
      by_cases hE : ∃ l, T l = ∅
      · obtain ⟨l, hl⟩ := hE
        obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hx0
        have hemp : (∅ : Finset κ) ∈ 𝒯 := by
          rw [← hl]
          exact hT l
        exact ⟨c0, hc0, fun _ => ⟨∅, hemp, by simp⟩⟩
      · push_neg at hE
        have eva_108 : ∀ l, (T l).Nonempty := fun l => by simpa [Finset.nonempty_iff_ne_empty] using hE l
        have hmem : ∀ c ∈ Fintype.piFinset T, x c ≠ 0 := fun c hc => Finset.prod_ne_zero_iff.1 h_loc_23203 c hc
        refine ⟨fun l => (eva_108 l).choose, hmem _ (Fintype.mem_piFinset.2 fun l => (eva_108 l).choose_spec),
          fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht => hmem _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
        by_cases h : l = i
        · subst h
          simpa using ht
        · rw [update_of_ne h]
          exact (eva_108 l).choose_spec
    have exists_generators_with_coordinate_ratios : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := by
      intro c d i
      have h := hrel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
        (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub
          ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) (fun τ _ => by
          simp only [eval_sub, eval_mul, eval_X]
          exact sub_eq_zero.2 (prod_mul_prod_swap_update (fun l => θ (indexed_coordinate_map_1 e l τ)) c d i))
      simp only [eval_sub, eval_mul, eval_X] at h
      exact sub_eq_zero.1 h
    have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
        x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := by
      intro c s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
        have h := exists_generators_with_coordinate_ratios (fun l => if l ∈ s then c0 l else c l) c0 i
        have h1 : update (fun l => if l ∈ s then c0 l else c l) i (c0 i) =
            fun l => if l ∈ insert i s then c0 l else c l := by
          funext l
          by_cases hl : l = i
          · subst hl
            simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]
        rw [h1] at h
        simp only [hi, ↓reduceIte] at h
        linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
    have h_loc_4046 : ∀ i (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ D.X, eval (θ τ) P = 0) →
        eval (fun t => x (update c0 i t)) P = 0 := by
      intro i k P hP hV
      have h := hrel k (rename (fun t => update c0 i t) P) hP.rename_isHomogeneous (fun τ hτ => by
        have hs := (frame_generator_lift_property e exists_uniform_valuation_bound_of_is_algebraic τ).1 hτ
        rw [eval_rename]
        have h3 : (PolynomialMethods.U.exists_combined_theta_data e θ τ ∘ fun t => update c0 i t) =
            fun t => (∏ l ∈ Finset.univ.erase i, θ (indexed_coordinate_map_1 e l τ) (c0 l)) * θ (indexed_coordinate_map_1 e i τ) t := by
          funext t
          show (∏ l, θ (indexed_coordinate_map_1 e l τ) (update c0 i t l)) = _
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self,
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
        rw [h3, PolynomialMatrix_4.U.product_locus_dimension_bound_1.eval_weighted_homogeneous_scale hP, hV _ (hs i), mul_zero])
      rw [eval_rename] at h
      exact h
    have h_loc_23111 : ∀ i, (fun t => x (update c0 i t)) ≠ 0 := fun i h => hc0 (by
      have := congrFun h (c0 i)
      simpa using this)
    choose τ hτ to_homogeneous_elimination_data using fun i => m.image _ (h_loc_23111 i) (h_loc_15538 i) (h_loc_4046 i)
    choose s hs0 hs using fun i => show ∃ s : ℂ, s ≠ 0 ∧ (fun t => x (update c0 i t)) = s • θ (τ i) from to_homogeneous_elimination_data i
    refine ⟨PolynomialMethods.U.block_diagonal_adjoint e τ, (exists_uniform_valuation_bound_of_is_algebraic.2.1 τ).2 hτ, ?_⟩
    show ∃ s : ℂ, s ≠ 0 ∧ x = s • PolynomialMethods.U.exists_combined_theta_data e θ (PolynomialMethods.U.block_diagonal_adjoint e τ)
    refine ⟨x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0))) (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i), ?_⟩
    funext c
    have hd := dec c Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
    have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := congrFun (hs i) (c i)
      simpa using this
    rw [Pi.smul_apply, smul_eq_mul]
    show x c = _ * ∏ i, θ (indexed_coordinate_map_1 e i (PolynomialMethods.U.block_diagonal_adjoint e τ)) (c i)
    simp only [block_diagonal_coordinate_apply]
    rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
    ring

end

theorem product_locus_dimension_bound : PolynomialMethods.U.product_locus_dimension_bound_1 := by
  intro D E j e C exists_uniform_valuation_bound_of_is_algebraic W K hK h_le_8262 hW
  have hM := (C.base 3 (by norm_num) (by norm_num)).1.model
  obtain ⟨h_arg_14064, hM'⟩ := projective_image_of_tuple_closure e exists_uniform_valuation_bound_of_is_algebraic (C.θ 3) (C.𝒯 3) hM
  have shifted_commutator_sandwich_eq_zero := SiegelGeometry.F.coordinate_field_of_extension_hypotheses SiegelGeometry.F.special_locus_height_bound
  have exists_bounded_integer_kernel_generators := SiegelGeometry.F.zilber_pink_of_coordinate_field_and_height shifted_commutator_sandwich_eq_zero SiegelGeometry.F.zilber_pink_height_bound_holds_1
  have p2 := SiegelGeometry.F.binary_polynomial_of_height_bound shifted_commutator_sandwich_eq_zero SiegelGeometry.F.zilber_pink_height_bound_holds_1 exists_bounded_integer_kernel_generators SiegelGeometry.F.scaled_corrections_mem_valuation_subring_holds (SiegelGeometry.F.zilber_pink_height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1)
  have n1 := (SiegelGeometry.F.exists_symplectic_action_with_shift_holds _ _ _ (exists_bounded_integer_kernel_generators _ _ _ _ _ hM).1).2.2.2.2
  have power_growth_estimate_of_le_pow := (SiegelGeometry.F.exists_symplectic_action_with_shift_holds _ _ _ (exists_bounded_integer_kernel_generators _ _ _ _ _ hM').1).2.2.2
  have H : PolynomialMatrix_4.U.product_locus_dimension_bound_1.IrreducibleChartCriterion D.X (C.θ 3) E.X (PolynomialMethods.U.exists_combined_theta_data e (C.θ 3)) (SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3)))
      (SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family (C.θ 3))) (SiegelGeometry.F.matrix_domain_condition E.X (SiegelGeometry.F.exists_valuation_comparison_family (PolynomialMethods.U.exists_combined_theta_data e (C.θ 3))))
      (SiegelGeometry.F.dim E.X (SiegelGeometry.F.exists_valuation_comparison_family (PolynomialMethods.U.exists_combined_theta_data e (C.θ 3)))) (PolynomialMethods.U.block_diagonal_adjoint e) id := by
    refine ⟨fun W K a b => ((p2 _ _ _ _ _ hM).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, hM.ne, (SiegelGeometry.F.zilber_pink_height_bound_holds_1 _ _ _ _ _ hM').1,
      fun W W' a => (power_growth_estimate_of_le_pow.2 W a).2 W', fun τ h => ⟨(exists_uniform_valuation_bound_of_is_algebraic.2.1 τ).2 h, fun c => ?_⟩, Function.surjective_id⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · show (∏ i, C.θ 3 (indexed_coordinate_map_1 e i (PolynomialMethods.U.block_diagonal_adjoint e τ)) (c i)) = _
      simp only [block_diagonal_coordinate_apply, id]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.prime_specialization_of_uniformizer hW K
  exact ⟨p, h1, h2, h4.trans (power_growth_estimate_of_le_pow.1 _ _ h3)⟩

end PolynomialMethods.U.Pol_101
