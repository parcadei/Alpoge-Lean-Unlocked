module
public import P.TruncatedPolynomialDegree_M78228
public import P.AevalScaledAlgebraMapOfHomogeneous_M28587

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private def level_phase_set (M : ℕ) : Finset ℂ := (Finset.range (8 * M ^ 2 + 1)).image (residue_character_component M ^ ·)

private theorem residue_character_pow_mem (M n : ℕ) : residue_character_component M ^ n ∈ level_phase_set M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    simp [residue_character_component]
  · have hN : 8 * M ^ 2 ≠ 0 := by positivity
    have hζ : IsPrimitiveRoot (residue_character_component M) (8 * M ^ 2) := by
      have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
      rw [residue_character_component]
      convert h using 3
      push_cast
      ring
    refine Finset.mem_image.2 ⟨n % (8 * M ^ 2), Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.mod_lt n (Nat.pos_of_ne_zero hN)
      omega
    · conv_rhs => rw [← Nat.mod_add_div n (8 * M ^ 2), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem character_pow_smul_mem {M : ℕ} (n : ℕ) {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M) :
    residue_character_component M ^ n • F ∈ rational_polynomial_subalgebra g M := by
  rw [Algebra.smul_def, map_pow]
  exact mul_mem (pow_mem (residue_character_mem_subalgebra M) n) hF

private theorem exists_finite_rational_polynomial_family {M : ℕ} {F : polynomial_index_space_1 g} (T : Finset (polynomial_index_space_1 g))
    (hT : ∀ G ∈ T, G ∈ rational_polynomial_subalgebra g M)
    (h : ∀ Γ : SmoothDomainSurjection g M, ∃ G ∈ T, ∃ n : ℕ, F = residue_character_component M ^ n • Γ.torus_approximation_of_linear_maps G) :
    ∃ S : Finset (polynomial_index_space_1 g), (∀ G ∈ S, G ∈ rational_polynomial_subalgebra g M) ∧
      ∀ Γ : SmoothDomainSurjection g M, ∃ G ∈ S, Γ.torus_approximation_of_linear_maps G = F := by
  classical
  refine ⟨(level_phase_set M ×ˢ T).image fun p => p.1 • p.2, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨c, H⟩, hp, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hc, hH⟩ := Finset.mem_product.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact character_pow_smul_mem k (hT H hH)
  · obtain ⟨G, hG, n, rfl⟩ := h Γ
    refine ⟨residue_character_component M ^ n • G, Finset.mem_image.2 ⟨(residue_character_component M ^ n, G), ?_, rfl⟩, map_smul _ _ _⟩
    exact Finset.mem_product.2 ⟨residue_character_pow_mem M n, hG⟩

private theorem combine_smul (c : polynomial_grid g → ℂ) (F : polynomial_grid g → polynomial_index_space_1 g) :
    combine_polynomial_indices (fun s => c s • F s) = (∏ s, c s) • combine_polynomial_indices F := by
  have h : holomorphic_subalgebra.complement_jacobian (fun s => c s • F s) =
      algebraMap ℂ (polynomial_index_space_1 g) (∏ s, c s) * holomorphic_subalgebra.complement_jacobian F := by
    unfold holomorphic_subalgebra.complement_jacobian
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold combine_polynomial_indices
  rw [h]
  simp only [Algebra.smul_def]
  ring

private theorem torus_approximation_binary_op {M : ℕ} {F G : polynomial_index_space_1 g} (op : polynomial_index_space_1 g → polynomial_index_space_1 g → polynomial_index_space_1 g)
    (pri_108 : ∀ A B, A ∈ rational_polynomial_subalgebra g M → B ∈ rational_polynomial_subalgebra g M → op A B ∈ rational_polynomial_subalgebra g M)
    (hΓ : ∀ (Γ : SmoothDomainSurjection g M) A B, Γ.torus_approximation_of_linear_maps (op A B) = op (Γ.torus_approximation_of_linear_maps A) (Γ.torus_approximation_of_linear_maps B))
    (hF : ∃ S : Finset (polynomial_index_space_1 g), (∀ G ∈ S, G ∈ rational_polynomial_subalgebra g M) ∧
      ∀ Γ : SmoothDomainSurjection g M, ∃ G ∈ S, Γ.torus_approximation_of_linear_maps G = F)
    (hG : ∃ S : Finset (polynomial_index_space_1 g), (∀ H ∈ S, H ∈ rational_polynomial_subalgebra g M) ∧
      ∀ Γ : SmoothDomainSurjection g M, ∃ H ∈ S, Γ.torus_approximation_of_linear_maps H = G) :
    ∃ S : Finset (polynomial_index_space_1 g), (∀ H ∈ S, H ∈ rational_polynomial_subalgebra g M) ∧
      ∀ Γ : SmoothDomainSurjection g M, ∃ H ∈ S, Γ.torus_approximation_of_linear_maps H = op F G := by
  classical
  obtain ⟨SmoothHypersurfaces_1, h_mem_130, hF⟩ := hF
  obtain ⟨ProjectiveVarieties_1, h_loc_22808, hG⟩ := hG
  refine ⟨(SmoothHypersurfaces_1 ×ˢ ProjectiveVarieties_1).image fun p => op p.1 p.2, fun H hH => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨A, B⟩, hp, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
    exact pri_108 A B (h_mem_130 A hA) (h_loc_22808 B hB)
  · obtain ⟨A, hA, hAF⟩ := hF Γ
    obtain ⟨B, hB, h_lt_646⟩ := hG Γ
    refine ⟨op A B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, rfl⟩, ?_⟩
    rw [hΓ, hAF, h_lt_646]
theorem exists_common_torus_approximation {M : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M) :
    ∃ S : Finset (polynomial_index_space_1 g), (∀ G ∈ S, G ∈ rational_polynomial_subalgebra g M) ∧
      ∀ Γ : SmoothDomainSurjection g M, ∃ G ∈ S, Γ.torus_approximation_of_linear_maps G = F := by
  classical
  refine rational_polynomial_subalgebra_induction (p := fun F => ∃ S : Finset (polynomial_index_space_1 g), (∀ G ∈ S, G ∈ rational_polynomial_subalgebra g M) ∧
      ∀ Γ : SmoothDomainSurjection g M, ∃ G ∈ S, Γ.torus_approximation_of_linear_maps G = F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · refine ⟨{algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _,
      Γ.torus_approximation_of_linear_maps.commutes _⟩⟩
    rw [Finset.mem_singleton.1 hG]
    exact residue_character_mem_subalgebra M
  · intro q
    refine ⟨{algebraMap ℚ (polynomial_index_space_1 g) q}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hG]
      exact Subalgebra.algebraMap_mem _ q
    · exact RingHom.congr_fun (RingHom.ext_rat (Γ.torus_approximation_of_linear_maps.toRingHom.comp (algebraMap ℚ (polynomial_index_space_1 g)))
        (algebraMap ℚ (polynomial_index_space_1 g))) q
  · intro c
    refine exists_finite_rational_polynomial_family (Finset.univ.image (theta_constant M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hG
      exact derivation_matrix_mem M b
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm c)), _, Γ.theta_constant_transformation c⟩
  · intro E
    refine exists_finite_rational_polynomial_family (Finset.univ.image (rank_index_polynomial M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hG
      exact rank_index_mem_subalgebra M E'
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm ∘ E)), _, Γ.rank_polynomial_permutation E⟩
  · intro F G hF hG h_loc_17082 h_loc_3522
    exact torus_approximation_binary_op (· + ·) (fun _ _ => add_mem) (fun Γ => map_add Γ.torus_approximation_of_linear_maps) h_loc_17082 h_loc_3522
  · intro F G hF hG h_loc_17082 h_loc_3522
    exact torus_approximation_binary_op (· * ·) (fun _ _ => mul_mem) (fun Γ => map_mul Γ.torus_approximation_of_linear_maps) h_loc_17082 h_loc_3522
  · intro F hF h_loc_17082 f i
    obtain ⟨SmoothHypersurfaces_1, h_mem_130, h_mem_2241⟩ := h_loc_17082
    refine exists_finite_rational_polynomial_family ((Finset.univ ×ˢ SmoothHypersurfaces_1).image fun p : Frame g M × polynomial_index_space_1 g =>
      combine_polynomial_indices (Function.update (fun s => theta_constant M (p.1 s)) i p.2)) ?_ fun Γ => ?_
    · intro H hH
      obtain ⟨⟨f', G⟩, hp, rfl⟩ := Finset.mem_image.1 hH
      exact theta_update_mem_subalgebra (h_mem_130 G (Finset.mem_product.1 hp).2) f' i
    · obtain ⟨G, hG, h_loc_23403⟩ := h_mem_2241 Γ
      refine ⟨_, Finset.mem_image.2 ⟨(Γ.perm ∘ f, G), Finset.mem_product.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩,
        ∑ s, Function.update (fun s => Γ.exponent (f s)) i 0 s + Γ.det_cases_1, ?_⟩
      have height_bihomogeneous_le : Function.update (fun s => theta_constant M (f s)) i F = fun s =>
          residue_character_component M ^ Function.update (fun s => Γ.exponent (f s)) i 0 s •
            Γ.torus_approximation_of_linear_maps (Function.update (fun s => theta_constant M ((Γ.perm ∘ f) s)) i G s) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [h_loc_23403]
        · simp only [Function.update_of_ne hs, Function.comp_apply]
          exact Γ.theta_constant_transformation (f s)
      rw [height_bihomogeneous_le, combine_smul, Γ.action_combined_polynomial_indices, smul_smul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]

end w_arith.AbelianHeights_1
