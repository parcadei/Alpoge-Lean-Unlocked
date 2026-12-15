module
public import P.ExistsUniformIndepResiduePair_M59303
public import P.PairedIntegralsEqDiagonal_M30217

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {ζ : WeightedIrreducibilityBounds p m → M.F} {A A' N N' : WeightedIrreducibilityBounds p m}

namespace NormalizedWeightHypotheses
variable (h : NormalizedWeightHypotheses m κ ζ)
include h

theorem adj_100 (hA : weighted_bound_condition A) (hA' : weighted_bound_condition A') (c : IsCompl A A') : Mri_100.compatible_ring_filtrations (ζ A) (ζ A') := by
  rw [Mri_100.compatible_ring_filtrations, h.mod A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, box_zero_eq_top]

theorem the_104 (hA : A.FG) (hA' : FiniteIndexStabilizerSubgroup A') (c : IsCompl A A') (hN : weighted_bound_condition N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    Mri_100.weighted_witt_matrix_condition (ζ A) (ζ A') (ζ N) := by
  refine ((h.adj_100 (.inl hA) (.inr hA') c).filtration_split_iff _).2 ?_
  obtain ⟨e₁, e₂⟩ := complement_pair_bound_identities c e
  rcases hN with hN | hN
  · rw [h.pairing_eq_scaled_inf N A hN hA, h.bilinear_form_prime_submodules N A' hN hA', e₁, add_neg_cancel]
  · rw [matrix_family_pairing_comm, h.bilinear_form_prime_submodules A N hA hN, h.bilinear_form_eq_profile_mul_join N A' hN hA', e₂, neg_add_cancel]

theorem weighted_condition_of_is_compl (hA : A.FG) (hA' : FiniteIndexStabilizerSubgroup A') (c : IsCompl A A') (hN : weighted_bound_condition N) (e : N ≤ A ∨ N ≤ A') :
    Mri_100.weighted_witt_matrix_condition (ζ A) (ζ A') (ζ N) := by
  refine h.the_104 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem weighted_matrix_of_le_or_le (hA : A.FG) (hA' : FiniteIndexStabilizerSubgroup A') (c : IsCompl A A') (hN : weighted_bound_condition N) (e : A ≤ N ∨ A' ≤ N) :
    Mri_100.weighted_witt_matrix_condition (ζ A) (ζ A') (ζ N) := by
  refine h.the_104 hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

theorem zeta_join_of_disjoint (hN : weighted_bound_condition N) (hN' : weighted_bound_condition N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, box_zero_eq_top]

theorem zeta_add_of_codisjoint (hN : weighted_bound_condition N) (hN' : weighted_bound_condition N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, binary_sum_comm, box_zero_eq_top]

theorem integral_test_sq_eq_mul (hN : N.FG) : isi_100 (ζ N) ^ 2 = κ * weighted_pair_bound N ⊥ := by
  rw [← pairing_self_eq_norm_sq, h.pairing_eq_scaled_inf N N hN hN, inf_idem]

theorem zeta_hyperplane_family (g : fib_100 p m) : Mri_100.Pai_100 (fun l => ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l})) fun l => ζ (hyp g l) where
  adj_100 l := h.adj_100 (.inl (Submodule.fg_span_singleton _)) (.inr (hyp_satisfies_condition g l)) (is_compl_span_hyperplane g l)
  the_104 l l' := by
    have k := fun {N} => h.weighted_condition_of_is_compl (N := N) (Submodule.fg_span_singleton _) (hyp_satisfies_condition g l) (is_compl_span_hyperplane g l)
    have k' := fun {N} => h.weighted_matrix_of_le_or_le (N := N) (Submodule.fg_span_singleton _) (hyp_satisfies_condition g l) (is_compl_span_hyperplane g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (hyp_satisfies_condition g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (hyp_satisfies_condition g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end NormalizedWeightHypotheses

namespace FlatNormalSpectralCones
variable (h : FlatNormalSpectralCones m κ ζ)
include h

theorem related_matrix_images_root (hN : weighted_bound_condition N) : RelatedMatrixImages (ζ N) :=
  let ⟨g, hg⟩ := hN.exists_uniform_indep_residue_pair
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem measure_singleton_eq_zero (hN : weighted_bound_condition N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).exists_computable_theta_level {a} = 0 := (h.related_matrix_images_root hN).measure_singleton_eq_zero h0 a
end FlatNormalSpectralCones

end Ari_102.Pri_101
