module
public import P.DerivationExtensionCriterion_M12791

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.AnalyticLocalSection

private def germ_embedding_refl (X : AnalyticLocalSection) : AnalyticLocalSection.GermEmbedding X X where
  j := RingHom.id X.K
  e := Function.Embedding.refl _
  coord _ := rfl
  const _ hx := hx
  size _ _ hx := hx
  val _ hx := ⟨hx, rfl⟩

private theorem derivation_span_vanishes_on_subfield {K ι : Type} [Field K] [CharZero K] {S : Set K}
    {v : ι → Derivation ℚ K K} (wed_100 : ∀ a, ∀ x ∈ S, v a x = 0) {u : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) : ∀ x ∈ S, u x = 0 := by
  intro x hx
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact wed_100 a x hx
  | zero => exact Derivation.zero_apply x
  | add y z _ _ hy hz => rw [Derivation.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [Derivation.smul_apply, hy, smul_zero]

private theorem derivation_criterion_of_separated_basis (X : AnalyticLocalSection) (g r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
    (wed_100 : X.SeparatedBasisData g v) : DerivationExtensionCriterion (germ_embedding_refl X) v v := by
  intro u
  constructor
  · intro hu
    refine ⟨derivation_span_vanishes_on_subfield (S := (X.κ : Set X.K)) wed_100.1 hu, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hu
    exact ⟨c, fun x => by simp [germ_embedding_refl]⟩
  · rintro ⟨-, c, hc⟩
    have hu : u = ∑ a, c a • v a := by
      ext x
      have hx := hc x
      simp only [germ_embedding_refl, RingHom.id_apply] at hx
      simp [hx]
    rw [hu]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem prime_submodule_bound : local_prime_absolute_condition := by
  intro G scaled_span_pow_mul_mem X E Φ Φ' r g v J hX hΦ h_analytic_55 hsub wed_100
  exact scaled_span_pow_mul_mem X X (germ_embedding_refl X) E Φ Φ' r r g g v v J le_rfl hX hX hΦ h_analytic_55
    (fun f hf => hsub hf) wed_100 wed_100 (derivation_criterion_of_separated_basis X g r v wed_100)

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
