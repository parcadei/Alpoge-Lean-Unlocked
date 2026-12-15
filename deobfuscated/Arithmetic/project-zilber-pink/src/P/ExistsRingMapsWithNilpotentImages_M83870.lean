import P.SumPullbackEqOfBilinearFormEq_M07048
import P.PadicComplexValuation_M34871

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.analytic_polynomial_data_condition_1
open Matrix Module Complex finite_scale_index.L finite_scale_index.Top.U finite_scale_index.H.AlgebraicFunctions finite_scale_index.fib_100.ProjectivePolynomials finite_scale_index.Top.AbsoluteValueExtension
open has_prescribed_valuation_exponents (InvariantTensorStabilizer definable_coordinate_bounds)
open multivariate_polynomial_analytic_hypothesis (Pad_200)
open H (exists_bounded_conjugate_cocharacter)
open integral_matrix_polynomial_bound (WeightedPullbackData)
variable {n : ℕ} {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {α β : transform_compatible D.n ℚ} {d d' : ℕ}

theorem exists_stabilizer_fixing_embeddings (c : D.complex_matrix_function_condition y) (K : Top.BoundedLieFiltration) [FiniteDimensional ℚ K] [IsGalois ℚ K] (gram_pairing_constraint : I ∈ K) (eventually_residue_span_bound : ∀ i, block_mem_lie_algebra_iff y i ∈ K) :
    ∃ s : (K ≃ₐ[ℚ] K) → InvariantTensorStabilizer, (∀ τ (a : K), s τ a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.OrderedFamilyIso D g ∧ exists_positive_trace_ratio g *ᵥ y = y ∧
      g.map Rat.cast = ((Finset.univ.toList.map s).map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod := by
  classical
  let ι : transform_compatible D.n K →+* transform_compatible D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have cont_diff_at_smul_fderiv_apply : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have tendsto_inv_pow_at_top_zero : D.complex_structure_intertwine y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, eventually_residue_span_bound i⟩, map_matrix_ad _ _⟩
  have mul_106 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.exi_101 y ∈ ι.range := neg_mem (cont_diff_at_smul_fderiv_apply _ mul_106 _ (add_mem (cont_diff_at_smul_fderiv_apply _ gram_pairing_constraint _ tendsto_inv_pow_at_top_zero) (pow_mem tendsto_inv_pow_at_top_zero 2)))
  have r2 : D.pm y ∈ ι.range := cont_diff_at_smul_fderiv_apply _ mul_106 _ (sub_mem (cont_diff_at_smul_fderiv_apply _ gram_pairing_constraint _ tendsto_inv_pow_at_top_zero) (pow_mem tendsto_inv_pow_at_top_zero 2))
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((exists_bounded_conjugate_cocharacter D y a).map σ) (exists_bounded_conjugate_cocharacter D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.complex_structure_intertwine y)) (D.complex_structure_intertwine y) := by
      have := ad_mul_vec_eq_commutator (L := D.L) (block_mem_lie_algebra_iff y) (σ.symm ∘ block_mem_lie_algebra_iff y)
      rw [show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ _ = 0 from complex_structure_mul_conjugate c _, ad_zero_2] at this
      exact (congrArg (Commute · _) (map_matrix_ad σ.symm.toRingHom (block_mem_lie_algebra_iff y))).mpr (sub_eq_zero.1 this.symm).symm
    exact commute_cocharacter_of_commute b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commute_cocharacter_of_commute a k).map σ.mapMatrix).symm)
  refine ⟨s, hs, fun a mem_level_three_of_related a0 => ?_⟩
  have l1 := Finset.nodup_toList (Finset.univ : Finset (K ≃ₐ[ℚ] K))
  have exists_square_decomposition_of_quartic := fun τ : K ≃ₐ[ℚ] K => Finset.mem_toList.2 (Finset.mem_univ τ)
  generalize (Finset.univ : Finset (K ≃ₐ[ℚ] K)).toList = l at l1 exists_square_decomposition_of_quartic ⊢
  obtain ⟨m, hm⟩ : exists_bounded_conjugate_cocharacter D y a ∈ ι.range := add_mem (add_mem (cont_diff_at_smul_fderiv_apply _ mem_level_three_of_related _ r1) (cont_diff_at_smul_fderiv_apply _ (inv_mem mem_level_three_of_related) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (exists_bounded_conjugate_cocharacter D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (exists_square_decomposition_of_quartic τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, exists_square_decomposition_of_quartic _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ : SurjectiveParabolicLieEndomorphism D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y := by
    rw [eg]
    refine List.prod_induction (fun M => SurjectiveParabolicLieEndomorphism D.L M ∧ IsUnit M ∧ M *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := cocharacter_mul_inv c.1 a0
    have z : exists_bounded_conjugate_cocharacter D y a *ᵥ (σ.symm ∘ block_mem_lie_algebra_iff y) = σ.symm ∘ block_mem_lie_algebra_iff y := by
      rw [conjugate_cocharacter_mul_vec a (s := 0) (by rw [corrected_block_apply, smul_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ _ = 0 from complex_structure_mul_conjugate c _, smul_zero, zero_smul])]
      simp [exi_103]
    refine ⟨map_ad_intertwining σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (exists_bounded_conjugate_cocharacter D y a) (σ.symm ∘ block_mem_lie_algebra_iff y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : exists_positive_trace_ratio (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((complexify_mul_vec_1 _ y).trans ((congrArg (· *ᵥ block_mem_lie_algebra_iff y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans lift_compatibility_of_intertwining)) i)
  exact ⟨of g, ideal_bound_of_field_conditions c.1 g1 g2 fx, fx, eg⟩

theorem is_integral_adjoin_iff_monic_eval_eq_zero {A : transform_compatible n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : transform_compatible n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem den_mul_matrix_eq_one {A B : transform_compatible n ℚ} (h : ∀ i j, (d * A i j).den = 1) (h' : ∀ i j, (d' * B i j).den = 1) :
    ∀ i j, ((d * d' : ℕ) * (A * B) i j).den = 1 :=
  let ⟨a, e⟩ := is_integral_adjoin_iff_monic_eval_eq_zero.1 h; let ⟨b, e'⟩ := is_integral_adjoin_iff_monic_eval_eq_zero.1 h'
  is_integral_adjoin_iff_monic_eval_eq_zero.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem homogenize_mul_2 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨rectangular_matrix_condition.mul h'.1 h.1, fun y a => by
  change exists_positive_trace_ratio (α * β) *ᵥ y ∈ _
  rw [matrix_transform_mul_1, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem weighted_pullback_comp (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d' β) : WeightedPullbackData D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', homogenize_mul_2 b b', γ' * γ, homogenize_mul_2 e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨den_mul_matrix_eq_one (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ den_mul_matrix_eq_one (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem exists_left_inverse_pullback (h : WeightedPullbackData D D d α) : ∃ β, WeightedPullbackData D D d β ∧ β * α = 1 :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; ⟨γ, ⟨a, e, α, b, g, f, fun k l => (i l k).symm⟩, f⟩
theorem weighted_pullback_of_level (lv : F.CanonicalHeights_1) {γ} (h : γ ∈ D.norm_kronecker_eq_mul 3) : WeightedPullbackData D D 1 (inv_height_bound_iff_mul_mem γ) :=
  have k := fun γ (h : γ ∈ D.norm_kronecker_eq_mul 3) => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, inv_height_bound_iff_mul_mem γ⁻¹, k _ (inv_mem h), (lift_mul_inv_and_inv_mul γ).2, (lift_mul_inv_and_inv_mul γ).1, fun i j => by simp [inv_height_bound_iff_mul_mem]⟩
theorem hom_intertwines_adjoint (h : D.Hom D α) (e : exists_positive_trace_ratio α *ᵥ x = x) (σ : InvariantTensorStabilizer) : ad D.L ℂ (transfer_derivation_bounds x σ) * minpoly_eq_of_monic_irreducible ℂ α = minpoly_eq_of_monic_irreducible ℂ α * ad D.L ℂ (transfer_derivation_bounds x σ) := by
  rw [rectangular_matrix_condition.derivation_valuation_bound_mono ℂ h.1, transfer_derivation_bounds, ← exists_combined_theta_data, mulVec_smul, show minpoly_eq_of_monic_irreducible ℂ α *ᵥ block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff x from (congrArg (· *ᵥ block_mem_lie_algebra_iff x)
    (Matrix.ext fun i j => (ofReal_ratCast _).symm)).trans ((complexify_mul_vec_1 _ x).symm.trans (congrArg block_mem_lie_algebra_iff e))]
theorem exists_coprime_multiplier {p : ℕ} (v : Pad_200 p) (hx : x ∈ D.X) (h : D.OrderedFamilyIso D α) (e : exists_positive_trace_ratio α *ᵥ x = x) (a : minpoly_eq_of_monic_irreducible ℂ α ∈ (power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul).matrix) {M}
    (b : M ∈ (power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul).matrix) (i : minpoly_eq_of_monic_irreducible ℂ α * M = 1) : ∃ d, d.Coprime p ∧ WeightedPullbackData D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => by
    have := congrArg det i
    rw [det_mul, minpoly_eq_of_monic_irreducible, ← Rat.cast_det, z, Rat.cast_zero, zero_mul, det_one] at this
    exact zero_ne_one this
  have f := nonsing_inv_mul α u
  obtain rfl : minpoly_eq_of_monic_irreducible ℂ α⁻¹ = M := by rw [← mul_one (minpoly_eq_of_monic_irreducible ℂ α⁻¹), ← i, ← mul_assoc, ← map_rational_matrix_mul_1, f, matrix_invariant_one, one_mul]
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (α q.1 q.2).den * (α⁻¹ q.2 q.1).den, Nat.Coprime.prod_left fun q _ =>
    (den_coprime_of_mem_valuation_ring v (a _ _)).mul_left (den_coprime_of_mem_valuation_ring v (b _ _)), Finset.prod_pos fun q _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), h.2.2, α⁻¹,
    (ideal_bound_of_field_conditions hx (SurjectiveParabolicLieEndomorphism.exi_104 (rectangular_matrix_condition.derivation_valuation_bound_mono ℂ h.2.2.1) i) (IsUnit.of_mul_eq_one_right _ i) (by
      rw [← congrArg (exists_positive_trace_ratio α⁻¹ *ᵥ ·) e, mulVec_mulVec, ← matrix_transform_mul_1, f, trace_ratio_one, one_mulVec])).2.2, f, mul_nonsing_inv α u, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (α q.1 q.2).den * (α⁻¹ q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩
theorem map_conjugate_cocharacter (a : ℂ) (σ : InvariantTensorStabilizer) : (exists_bounded_conjugate_cocharacter D x a).map σ = σ a • algebra_transform_2 (ad D.L ℂ (transfer_derivation_bounds x σ)) + (σ a)⁻¹ • algebra_transform_1 (ad D.L ℂ (transfer_derivation_bounds x σ)) +
    (1 - algebra_transform_2 (ad D.L ℂ (transfer_derivation_bounds x σ)) - algebra_transform_1 (ad D.L ℂ (transfer_derivation_bounds x σ))) := by
  have s : ∀ (c : ℂ) (M : transform_compatible D.n ℂ), σ.toRingHom.mapMatrix (c • M) = σ c • σ.toRingHom.mapMatrix M := fun c M =>
    Matrix.ext fun i j => map_mul σ _ _
  change σ.toRingHom.mapMatrix _ = _
  simp only [corrected_block_galois_map, exists_bounded_conjugate_cocharacter, hypersurface_evaluation_eq, pm_eq_coordinate_eval, algebra_transform_2, algebra_transform_1, map_add, map_sub, map_mul, map_one, s, map_inv₀, map_ofNat]
theorem mapped_matrix_eigenvector (a : ℂ) (σ : InvariantTensorStabilizer) {s : ℂ} {z} (e : ad D.L ℂ (transfer_derivation_bounds x σ) *ᵥ z = s • z) : (exists_bounded_conjugate_cocharacter D x a).map σ *ᵥ z = exi_103 (σ a) s • z := by
  simp only [map_conjugate_cocharacter, algebra_transform_2, algebra_transform_1, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_smul, exi_103]
  module
theorem map_cocharacter_mem_matrix {R : Subring ℂ} {a : ℂ} {σ : InvariantTensorStabilizer} (t : (2 : ℂ)⁻¹ ∈ R) (h : ∀ i, transfer_derivation_bounds x σ i ∈ R) (a1 : σ a ∈ R) (a2 : (σ a)⁻¹ ∈ R) :
    (exists_bounded_conjugate_cocharacter D x a).map σ ∈ R.matrix := by
  have s : ∀ c ∈ R, ∀ M : transform_compatible D.n ℂ, M ∈ R.matrix → c • M ∈ R.matrix := fun c u M w i j => R.mul_mem u (w i j)
  have k : ad D.L ℂ (transfer_derivation_bounds x σ) ∈ R.matrix := sum_mem fun i _ => s _ (h i) _ fun _ _ => intCast_mem R _
  have shifted_commutator_sandwich_eq_zero : algebra_transform_2 _ ∈ R.matrix := s _ t _ (sub_mem (mul_mem k k) k)
  have mul_106 : algebra_transform_1 _ ∈ R.matrix := s _ t _ (add_mem k (mul_mem k k))
  exact map_conjugate_cocharacter a σ ▸ add_mem (add_mem (s _ a1 _ shifted_commutator_sandwich_eq_zero) (s _ a2 _ mul_106)) (sub_mem (sub_mem (one_mem _) shifted_commutator_sandwich_eq_zero) mul_106)
theorem list_product_eigenvector {ι : Type} {M : ι → transform_compatible n ℂ} {f : ι → ℂ} {z} (h : ∀ i, M i *ᵥ z = f i • z) (l : List ι) :
    (l.map M).prod *ᵥ z = (l.map f).prod • z := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul,
      mul_comm]
def exists_ring_maps_with_nilpotent_images (k : ℤ) : ℤ := if k = 0 then 2 else if k = 1 then 4 else 1
theorem curve_point_vanishing_of_fiber_hypotheses {k : ℤ} (h : |k| ≤ 1) : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 h; omega
section
variable {p : ℕ} (v : Pad_200 p) {a b : ℂ} {k k' : ℤ}
theorem valuation_le_inv_of_integral_mul (h : IsIntegral ℤ a) : v.ν a ≤ 1 := mem_valuation_subring_of_is_integral { power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul with
  mem_or_inv_mem' := fun x => (le_total (v.ν x) 1).imp id fun l => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ l) } h
theorem valuation_one_of_sub_one (h : v.ν (a - 1) < 1) : v.ν a = 1 := by simpa using one_add_sum_le_prod v.nonarchimedean_sum_le_one_mul h
theorem principal_units_mul (h : v.ν (a - 1) < 1) (h' : v.ν (b - 1) < 1) : v.ν (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact abs_add_lt v.nonarchimedean_sum_le_one_mul (by rwa [map_mul, valuation_one_of_sub_one v h, one_mul]) h
theorem scaled_value_eq_twice (h : v.ν (a - 1) < 1) (l : |k| ≤ 1) : v.ν (exi_103 a k - 1) < 1 ∧ exi_103 (2 * a) k * exists_ring_maps_with_nilpotent_images k = 2 * exi_103 a k := by
  have a0 : a ≠ 0 := v.ν.pos_iff.1 (one_pos.trans_eq (valuation_one_of_sub_one v h).symm)
  obtain rfl | rfl | rfl := curve_point_vanishing_of_fiber_hypotheses l
  · simp [exi_103, exists_ring_maps_with_nilpotent_images]
  · refine ⟨?_, by simp [exi_103, exists_ring_maps_with_nilpotent_images]; ring⟩
    rwa [show exi_103 a (1 : ℤ) - 1 = -a⁻¹ * (a - 1) by simp [exi_103]; field_simp; ring, map_mul, v.ν.map_neg, map_inv₀, valuation_one_of_sub_one v h,
      inv_one, one_mul]
  · exact ⟨by simpa [exi_103] using h, by simp [exi_103, exists_ring_maps_with_nilpotent_images]⟩
theorem close_parameters_have_equal_indices (mul_vec_mem : ¬ p ∣ 6) (l : |k| ≤ 1) (l' : |k'| ≤ 1) (h : v.ν (a * exists_ring_maps_with_nilpotent_images k / 2 - 1) < 1) (h' : v.ν (b * exists_ring_maps_with_nilpotent_images k' / 2 - 1) < 1)
    (e : v.ν (a - b) < 1) : k = k' := by_contra fun z => by
  have u : ∀ t : ℤ, t ∣ 6 ^ 2 → v.ν t = 1 := fun t w => exists_adjoin_coeffs_of_valuation_cover v.nonarchimedean_sum_le_one_mul v.hp.1 (has_prescribed_valuation_exponents.valuation_aeval_le_height_pow v) fun q =>
    mul_vec_mem (v.hp.1.dvd_of_dvd_pow (n := 2) (by exact_mod_cast q.trans w))
  have t : exists_ring_maps_with_nilpotent_images k ∣ 6 ^ 2 ∧ exists_ring_maps_with_nilpotent_images k' ∣ 6 ^ 2 ∧ exists_ring_maps_with_nilpotent_images k - exists_ring_maps_with_nilpotent_images k' ∣ 6 ^ 2 := by
    revert z
    obtain rfl | rfl | rfl := curve_point_vanishing_of_fiber_hypotheses l <;> obtain rfl | rfl | rfl := curve_point_vanishing_of_fiber_hypotheses l' <;> decide
  have mem_subfield_of_algebraic_sequence : v.ν 2 = 1 := by simpa using u 2 (by decide)
  have evr_100 := valuation_one_of_sub_one v h'
  rw [map_div₀, map_mul, u _ t.2.1, mem_subfield_of_algebraic_sequence, mul_one, div_one] at evr_100
  have := abs_sub_lt v.nonarchimedean_sum_le_one_mul (abs_sub_lt v.nonarchimedean_sum_le_one_mul h h') (show v.ν ((a - b) * exists_ring_maps_with_nilpotent_images k / 2) < 1 by rwa [map_div₀, map_mul, u _ t.1, mem_subfield_of_algebraic_sequence, mul_one, div_one])
  rw [show _ - _ - (a - b) * exists_ring_maps_with_nilpotent_images k / 2 = b * (exists_ring_maps_with_nilpotent_images k - exists_ring_maps_with_nilpotent_images k' : ℤ) / 2 by push_cast; ring, map_div₀, map_mul, u _ t.2.2, mem_subfield_of_algebraic_sequence, evr_100] at this
  simp at this
end

def BoundedProductRing (D : IsHypersurfacePresentation) {p : ℕ} (v : Pad_200 p) (x : complex_coordinate_condition D.n ℝ) (δ : transform_compatible D.n ℚ) : Prop := (∃ d, d.Coprime p ∧ WeightedPullbackData D D d δ) ∧ integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials δ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ *ᵥ z = b • z → ad D.L ℂ (I • block_mem_lie_algebra_iff x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ definable_coordinate_bounds δ, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (b - q) < ε) ∧ ∀ b' ∈ definable_coordinate_bounds δ, v.ν (b - b') < 1 → wt b = wt b'
theorem derivation_frame_base_change (c : D.complex_matrix_function_condition x) {N p : ℕ} (exi_145 : D.subalgebra_compatibility (D.subobject_of_weighted_submodule x) N) (v : Pad_200 p) (mul_vec_mem : ¬ p ∣ 6) (residue_comparison_coordinate_transform : ¬ (p : ℤ) ∣ N * (scaled_mul_mem_filtration D.L ℤ).det)
    (K : Top.BoundedLieFiltration) [FiniteDimensional ℚ K] [IsGalois ℚ K] (gram_pairing_constraint : I ∈ K) (admissible_of_bounded_matrix_tests : ∀ i, block_mem_lie_algebra_iff x i ∈ K) (o : has_prescribed_valuation_exponents.One v K) :
    ∃ δ, BoundedProductRing D v x δ := by
  classical
  obtain ⟨s, hs, t⟩ := exists_stabilizer_fixing_embeddings c K gram_pairing_constraint admissible_of_bounded_matrix_tests
  obtain ⟨a, a1, a2⟩ := exists_nonarchimedean_approximation v.nonarchimedean_sum_le_one_mul v.hp.1.ne_zero (has_prescribed_valuation_exponents.valuation_aeval_le_height_pow v) o.2
  have mem_subfield_of_algebraic_sequence : v.ν 2 = 1 := by
    simpa using exists_adjoin_coeffs_of_valuation_cover v.nonarchimedean_sum_le_one_mul v.hp.1 (has_prescribed_valuation_exponents.valuation_aeval_le_height_pow v) (t := 2) fun q => mul_vec_mem ((Int.natCast_dvd.1 q).trans (by decide))
  replace a1 : v.ν (a / 2 - 1) < 1 := by rwa [show (a : ℂ) / 2 - 1 = (a - 2) / 2 by ring, map_div₀, mem_subfield_of_algebraic_sequence, div_one]
  have a3 : ∀ τ, v.ν (s τ a) = 1 := fun τ => by
    rw [hs]
    obtain rfl | e := eq_or_ne τ 1
    · simpa [mem_subfield_of_algebraic_sequence] using valuation_one_of_sub_one v a1
    · exact valuation_one_of_sub_one v (a2 τ e)
  have a0 : (a : ℂ) ≠ 0 := fun z => by simpa [z] using a3 1
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := t a a.2 a0
  rw [List.map_map] at lift_compatibility_of_intertwining
  have hi : ∀ σ i, transfer_derivation_bounds x σ i ∈ power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul := fun σ i => by
    have := valuation_le_inv_of_integral_mul v (is_integral_scaled_derivation c exi_145 σ i)
    rwa [← Int.cast_natCast, ← Int.cast_mul, map_mul, exists_adjoin_coeffs_of_valuation_cover v.nonarchimedean_sum_le_one_mul v.hp.1 (has_prescribed_valuation_exponents.valuation_aeval_le_height_pow v) residue_comparison_coordinate_transform, one_mul] at this
  have t2 : (2 : ℂ)⁻¹ ∈ power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul := (map_inv₀ v.ν 2).trans_le (by rw [mem_subfield_of_algebraic_sequence, inv_one])
  have le_one_sub_inv_mul : ∀ τ, (s τ a)⁻¹ ∈ power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul := fun τ => (map_inv₀ v.ν _).trans_le (by rw [a3, inv_one])
  obtain ⟨m1, M, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ : minpoly_eq_of_monic_irreducible ℂ g ∈ (power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul).matrix ∧ ∃ M ∈ (power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul).matrix, minpoly_eq_of_monic_irreducible ℂ g * M = 1 := by
    rw [minpoly_eq_of_monic_irreducible, lift_compatibility_of_intertwining]
    refine List.prod_induction (fun A : transform_compatible D.n ℂ => A ∈ (power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul).matrix ∧ ∃ M ∈ (power_series_evaluation_condition v.nonarchimedean_sum_le_one_mul).matrix, A * M = 1)
      (fun A B ⟨p1, M, p2, projection_eq_of_bracket_eq_zero⟩ ⟨bracket_quadratic_form_le, M', definable_formula_exists_arrays, eva_104⟩ => ⟨mul_mem p1 bracket_quadratic_form_le, M' * M, mul_mem definable_formula_exists_arrays p2, by
        rw [mul_assoc, ← mul_assoc B, eva_104, one_mul, projection_eq_of_bracket_eq_zero]⟩) ⟨one_mem _, 1, one_mem _, one_mul _⟩ (List.forall_mem_map.2 fun τ _ =>
      ⟨map_cocharacter_mem_matrix t2 (hi _) (a3 τ).le (le_one_sub_inv_mul τ), _, map_cocharacter_mem_matrix (a := (a : ℂ)⁻¹) t2 (hi (s τ)) (by rw [map_inv₀]; exact le_one_sub_inv_mul τ)
        (by rw [map_inv₀, inv_inv]; exact (a3 τ).le), ?_⟩)
    exact (map_mul (s τ).mapMatrix _ _).symm.trans (by rw [(cocharacter_mul_inv c.1 a0).2, map_one])
  have key : ∀ b z (k : ℤ), z ≠ 0 → |k| ≤ 1 → minpoly_eq_of_monic_irreducible ℂ g *ᵥ z = b • z → ad D.L ℂ (transfer_derivation_bounds x (.refl ℂ)) *ᵥ z = (k : ℂ) • z →
      b ∈ K ∧ v.ν (b * exists_ring_maps_with_nilpotent_images k / 2 - 1) < 1 := fun b z k z0 shifted_commutator_sandwich_eq_zero e1 e2 => by
    obtain ⟨u, ⟨u1 : minpoly_eq_of_monic_irreducible ℂ g *ᵥ u = b • u, triple_sub_one_mul_eq_zero : _ *ᵥ u = (k : ℂ) • u⟩, u0, f⟩ := symmetric_lift_of_box (F := fun τ => ad D.L ℂ (transfer_derivation_bounds x (s τ)))
      (fun τ => adjoint_cube_eq_self c.1 _) (fun _ _ => ad_mul_comm c (rational_matrix_bound_base c _) (rational_matrix_bound_base c _)) Finset.univ.toList
      (V := eval_sum_smul_basis (minpoly_eq_of_monic_irreducible ℂ g) b ⊓ eval_sum_smul_basis (ad D.L ℂ (transfer_derivation_bounds x (.refl ℂ))) k) (fun τ w m => ⟨commuting_preserves_eigenspace (hom_intertwines_adjoint g1.2.2 g2 _) _ w m.1,
        commuting_preserves_eigenspace (ad_mul_comm c (rational_matrix_bound_base c _) (rational_matrix_bound_base c _)) _ w m.2⟩) ⟨e1, e2⟩ z0
    choose κ h_mem_1338 h_le_5430 using fun τ => f τ (Finset.mem_toList.2 (Finset.mem_univ τ))
    rw [minpoly_eq_of_monic_irreducible, lift_compatibility_of_intertwining, Function.comp_def, list_product_eigenvector fun τ => mapped_matrix_eigenvector a (s τ) (h_le_5430 τ), Finset.prod_map_toList] at u1
    obtain rfl := smul_left_injective ℂ u0 u1
    rw [← show transfer_derivation_bounds x (s 1) = transfer_derivation_bounds x (.refl ℂ) from funext fun i => hs 1 ⟨_, mul_mem gram_pairing_constraint (admissible_of_bounded_matrix_tests i)⟩, h_le_5430] at triple_sub_one_mul_eq_zero
    obtain rfl := Int.cast_injective (smul_left_injective ℂ u0 triple_sub_one_mul_eq_zero)
    simp only [hs]
    refine ⟨prod_mem fun τ _ => ?_, ?_⟩
    · have := (τ a).2
      obtain e | e | e := curve_point_vanishing_of_fiber_hypotheses (h_mem_1338 τ) <;> simp [exi_103, e]
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 1), mul_assoc, show (((1 : K ≃ₐ[ℚ] K) a : K) : ℂ) = 2 * (a / 2) by
        simp; ring, (scaled_value_eq_twice v a1 shifted_commutator_sandwich_eq_zero).2, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero]
      exact principal_units_mul v (Finset.prod_induction _ (fun w => v.ν (w - 1) < 1) (fun _ _ => principal_units_mul v) (by simp) fun τ m =>
        (scaled_value_eq_twice v (a2 τ (Finset.ne_of_mem_erase m)) (h_mem_1338 τ)).1) (scaled_value_eq_twice v a1 shifted_commutator_sandwich_eq_zero).1
  have ex : ∀ b ∈ definable_coordinate_bounds g, b ∈ K ∧ ∃ k, |k| ≤ 1 ∧ v.ν (b * exists_ring_maps_with_nilpotent_images k / 2 - 1) < 1 := fun b m =>
    let ⟨_, z0, e⟩ := mem_eval_image_iff.1 m
    let ⟨u, u1, u0, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_small_weight_eigenvector (adjoint_cube_eq_self c.1 _) (commuting_preserves_eigenspace (hom_intertwines_adjoint g1.2.2 g2 (.refl ℂ)) b) e z0
    (key b u k u0 shifted_commutator_sandwich_eq_zero u1 mul_106).imp_right fun w => ⟨k, shifted_commutator_sandwich_eq_zero, w⟩
  refine ⟨g, exists_coprime_multiplier v c.1 g1 g2 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply, g2,
    fun b => Classical.epsilon fun k => |k| ≤ 1 ∧ v.ν (b * exists_ring_maps_with_nilpotent_images k / 2 - 1) < 1, fun z b => wt (adjoint_cube_eq_self c.1 (.refl ℂ))
      (hom_intertwines_adjoint g1.2.2 g2 _) fun u k u0 shifted_commutator_sandwich_eq_zero e1 e2 => ?_, fun b m => ⟨o.2 b (ex b m).1, fun b' m' => ?_⟩⟩
  · have := Classical.epsilon_spec (ex b (mem_eval_image_iff.2 ⟨u, u0, e1⟩)).2
    exact close_parameters_have_equal_indices v mul_vec_mem shifted_commutator_sandwich_eq_zero this.1 (key b u k u0 shifted_commutator_sandwich_eq_zero e1 e2).2 this.2 (by simp)
  · have := Classical.epsilon_spec (ex b m).2
    have t' := Classical.epsilon_spec (ex b' m').2
    exact close_parameters_have_equal_indices v mul_vec_mem this.1 t'.1 this.2 t'.2
end finite_scale_index.analytic_polynomial_data_condition_1
