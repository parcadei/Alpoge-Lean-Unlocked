module
public import P.IntermediateFieldCondition_M54019
public import P.ExistsRangeHom_M05425
public import P.LinearIndependentOfIdentityMinor_M67905

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace intermediate_field_condition_108

def derivation_coordinate_map (ω : HomogeneousCoefficientSystem ρ) {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (o : Fin (r + 1))
    (x : Fin (r + 1) → L) : Derivation E L L →ₗ[L] (Fin ω.g → L) where
  toFun D a := ω.value_1 a o x D
  map_add' D D' := by funext a; simp [HomogeneousCoefficientSystem.value_1, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by funext a; simp [HomogeneousCoefficientSystem.value_1, Finset.mul_sum, mul_left_comm]

theorem map_mem_extended_span {K M κ : Type} [Field K] [Field M] [Algebra K M] {g : ℕ} (e : κ → Fin g → K)
    {v : Fin g → K} (wed_100 : v ∈ Submodule.span K (Set.range e)) :
    (fun a => algebraMap K M (v a)) ∈ Submodule.span M (Set.range fun j a => algebraMap K M (e j a)) := by
  let f : (Fin g → K) →ₗ[K] (Fin g → M) := LinearMap.pi fun a => (Algebra.linearMap K M).comp (LinearMap.proj a)
  have h1 : f v ∈ (Submodule.span K (Set.range e)).map f := Submodule.mem_map_of_mem wed_100
  rw [Submodule.map_span, ← Set.range_comp] at h1
  exact Submodule.span_le_restrictScalars K M _ h1

theorem homogeneous_coefficients_base_change (ω : HomogeneousCoefficientSystem ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (hgen : IntermediateField.adjoin E (Set.range ξ) = ⊤) {m : ℕ}
    (e : Fin m → Fin ω.g → E)
    (he : ∀ D : Derivation E K K,
      (fun a => ω.value_1 a o ξ D) ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)))
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.value_1 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  obtain ⟨n, y, hy⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := K) hgen
  obtain ⟨bas, transcendence_basis_scaled_option⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (C := K) (K := K) hy
  letI : Algebra K M := j.toRingHom.toAlgebra
  haveI : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := derivation_eq_sum_partial_1 (M := M) hy (fun i => bas i) transcendence_basis_scaled_option D
  have hsum : (fun a => ω.value_1 a o (fun l => j (ξ l)) D) =
      ∑ i, D (j (y i)) • fun a => algebraMap K M (ω.value_1 a o ξ (bas i)) := by
    funext a
    simp only [HomogeneousCoefficientSystem.value_1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => aeval_alg_hom_apply (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ i, D (j (y i)) * algebraMap K M (bas i (ξ l)) := fun l => parabolic_lie_automorphism_exp_of_nilpotent_ad (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have := map_mem_extended_span (M := M) _ (he (bas i))
  simpa [← IsScalarTower.algebraMap_apply] using this

end intermediate_field_condition_108

namespace HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws
variable {ω : HomogeneousCoefficientSystem ρ} {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
  [IsScalarTower k E K]

theorem homogeneous_addition_base_change (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) {P : G.FieldValuedPoint K} {p : G.FieldValuedPoint E}
    (h : P.Specialises_1 E p) : P.Specialises_1 E (G.map hρ (IsScalarTower.toAlgHom k E K) p) := by
  intro q e hq h0
  have hm := G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k E K) (FieldValuedPoint.base_change_compatible_rep p)
  obtain ⟨u, -, hrep⟩ := hm.exists_nonzero_smul_of_common_image (FieldValuedPoint.base_change_compatible_rep (G.map hρ (IsScalarTower.toAlgHom k E K) p))
  rw [hrep, intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K) (p.1.rep l)) q = algebraMap E K (aeval p.1.rep q) :=
    intermediate_field_condition_108.aeval_alg_hom_apply (Algebra.ofId E K) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem map_point_self (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ) (t : G.FieldValuedPoint E) :
    G.map hρ (IsScalarTower.toAlgHom k E E) t = t := by
  have h1 := G.ring_map_comp_compatible hρ (IsScalarTower.toAlgHom k E E) (IsScalarTower.toAlgHom k E E) t
  have h2 : (IsScalarTower.toAlgHom k E E).comp (IsScalarTower.toAlgHom k E E) = IsScalarTower.toAlgHom k E E := by
    ext; simp
  rw [h2] at h1
  exact G.map_injective_1 hρ _ h1

end HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws

theorem intermediate_field_condition_holds_7 : intermediate_field_condition_108 := by
  intro k _ _ r ι ρ hρ ω G commuting_matrix_polynomial_relation E K _ _ _ _ _ _ _ o ξ P hξ hP hgen hconst p q s hp hq hs
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨m, e, he⟩ := hconst
  have h_le_1624 : ∀ D : Derivation E K K, (fun a => ω.value_1 a o ξ D) ∈
      Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := fun D => (he _).1 ⟨D, trivial, rfl⟩
  let U := Submodule.span E (Set.range e)
  let h_loc_2271 := Module.finBasis E U
  let u : Fin (Module.finrank E U) → Fin ω.g → E := fun j => (h_loc_2271 j : Fin ω.g → E)
  have hu : LinearIndependent E u := h_loc_2271.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have h_mem_399 : ∀ j, e j ∈ Submodule.span E (Set.range u) := fun j => by
    have hj : e j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨h_loc_2271.repr ⟨e j, hj⟩, ?_⟩
    have := congrArg Subtype.val (h_loc_2271.sum_repr ⟨e j, hj⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := intermediate_field_condition_108.exists_common_field_extension k E K K
  have h_loc_18133 : P.Specialises_1 E P := fun _ _ _ h => h
  have hPs := G.homogeneous_addition_base_change hρ hs
  have S1 := G.field_point_specialization_comparison hρ i i' hi h_loc_18133 hPs
  have paired_coordinate_locus_1 := G.field_point_specialization_comparison hρ i i' hi hp hq
  obtain ⟨b, δ, x, h_lt_315, hx, h_loc_23814, hxc, -⟩ := S1.exists_siegel_combination_matrix hρ
  have h_ne_58 : IntermediateField.adjoin E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgen]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin E (Set.range x)
    let modular_invariant_identity : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    let analytic_relation_fraction : Fin (r + 1) → F := fun l => algebraMap E F ((-s).1.rep l)
    have hPx : (P - G.map hρ (IsScalarTower.toAlgHom k E K) s).BaseChangeCompatibility fun l => (F.val.restrictScalars k) (modular_invariant_identity l) := hx
    have hsy : (G.map hρ (IsScalarTower.toAlgHom k E K) (-s)).BaseChangeCompatibility fun l => (F.val.restrictScalars k) (analytic_relation_fraction l) :=
      G.base_change_compatibility_map hρ (IsScalarTower.toAlgHom k E K) (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (-s))
    obtain ⟨z, hz, -⟩ := G.base_change_compatibility_1 (F.val.restrictScalars k) Subtype.val_injective
      (F.val.restrictScalars k) modular_invariant_identity analytic_relation_fraction hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨c, -, h_loc_25149⟩ := hz.exists_nonzero_smul_of_common_image hP
    have ho : c * ((z o : F) : K) = 1 := by
      have := congrFun h_loc_25149 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have hcF : c ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun h_loc_25149 l]
    exact mul_mem hcF (z l).2
  have h_loc_19991 : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤ Algebra.trdeg E K := by
    let L := IntermediateField.adjoin E (Set.range δ)
    let h_loc_20475 : Fin (r + 1) → L := fun l => ⟨δ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    have h_loc_4882 : IntermediateField.adjoin E (Set.range h_loc_20475) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have extension_size_le : ω.projective_chart_condition_1 b h_loc_20475 := ⟨h_loc_23814.1, Subtype.ext h_loc_23814.2.1, fun i => Subtype.val_injective
      ((intermediate_field_condition_108.aeval_alg_hom_apply (L.val.restrictScalars k) h_loc_20475 (ρ i)).symm.trans (h_loc_23814.2.2 i))⟩
    let W := intermediate_field_condition_108.derivation_coordinate_map (E := E) ω b h_loc_20475
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := commuting_matrix_polynomial_relation L b h_loc_20475 extension_size_le (D.restrictScalars k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range h_loc_20475)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, h_loc_4882 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range h_loc_20475)))
    have h_loc_2359 : Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (e j a)) ≤
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun j => intermediate_field_condition_108.map_mem_extended_span u (h_mem_399 j))
    have hc : ∀ j : K →ₐ[E] K₂, ω.projective_chart_condition_1 o fun l => j (ξ l) := fun j =>
      ⟨hξ.1, by simp [hξ.2.1], fun i =>
        (intermediate_field_condition_108.aeval_alg_hom_apply (j.restrictScalars k) ξ (ρ i)).trans (by rw [hξ.2.2 i, map_zero])⟩
    have h_mem_2201 : ∀ D, (fun a => algebraMap L K₂ (W D a)) ∈
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) := by
      intro D
      obtain ⟨D₂, h_loc_679⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (C := L) (K := K₂) D
      have h_loc_3705 := G.base_change_compatibility_map hρ (i.restrictScalars k) hP
      have h_le_3344 := G.base_change_compatibility_map hρ (i'.restrictScalars k) hP
      have weierstrass_root_parameters : (fun a => algebraMap L K₂ (W D a)) =
          (fun a => ω.value_1 a o (fun l => i (ξ l)) D₂) - fun a => ω.value_1 a o (fun l => i' (ξ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (G.invariant K₂ _ _ _ _ δ o o b h_loc_3705 h_le_3344 h_lt_315 (hc i) (hc i') h_loc_23814 a (D₂.restrictScalars k))
        simp only [W, intermediate_field_condition_108.derivation_coordinate_map, LinearMap.coe_mk, AddHom.coe_mk, HomogeneousCoefficientSystem.value_1, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (intermediate_field_condition_108.aeval_alg_hom_apply (L.val.restrictScalars k) h_loc_20475 _).symm
        · exact (h_loc_679 (h_loc_20475 l)).symm
      rw [weierstrass_root_parameters]
      exact h_loc_2359 (Submodule.sub_mem _ (intermediate_field_condition_108.homogeneous_coefficients_base_change ω o ξ hgen e h_le_1624 i D₂)
        (intermediate_field_condition_108.homogeneous_coefficients_base_change ω o ξ hgen e h_le_1624 i' D₂))
    have h1 := intermediate_field_condition_108.adjoin_generators_bound (M := K₂) h_loc_4882 W hW u h_mem_2201
    have h2 := intermediate_field_condition_108.independent_vectors_in_derivation_image hgen (intermediate_field_condition_108.derivation_coordinate_map (E := E) ω o ξ) u hu
      fun j => by
        obtain ⟨D, -, hD⟩ := (he _).2 (intermediate_field_condition_108.map_mem_extended_span (M := K) e (h_loc_2271 j).2)
        exact ⟨D, hD⟩
    exact h1.trans h2
  have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) := by
    rw [h_ne_58, IntermediateField.topEquiv.trdeg_eq]; exact h_loc_19991
  have TypeARootRelations := S1.normalized_coordinate_transcendence_bound h_lt_315 hx h_loc_23814.2.1 hxc.2.1 ht
  have obs_100 := G.specializes_sub_map hρ (TypeARootRelations.trans paired_coordinate_locus_1) (-s)
  simpa only [map_neg, G.map_point_self hρ, sub_neg_eq_add, sub_add_cancel] using obs_100

end Corollaries_1.LogCotangent_1
