import P.DifferentialWeierstrassCoordinates_M32608
import P.ExistsMaximalIdealOfValuation_M21504

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.FiniteAlgebraModels
open Submodule
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (CartierOperatorData FermionicVacuumRelations valuation_extension_condition_holds_3 exists_iterate_close_to_constant)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.PrimeExponentSplitting (nonarchimedean_prod_bound prod_mem_prod_of_mem extend_scalars_span)
section
variable {Ω R L σ τ I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] [Fintype I] [DecidableEq I] {p : ℕ} {t : σ → Ω} {C₀ : Ω →+ Ω} {C : L →+ L}
theorem exists_cartier_decomposition (h₀ : CartierOperatorData p t C₀) {y : τ → R} {C' : R →+ R} {ι : I → R →ₐ[Ω] L} (hR : CartierOperatorData p (Sum.elim (algebraMap Ω R ∘ t) y) C')
    (hL : CartierOperatorData p (Sum.elim (algebraMap Ω L ∘ t) fun i : I × τ => ι i.1 (y i.2)) C) :
    ∃ (w : Ω → (I → σ ⊕ τ → Fin p) → Ω) (u : (σ ⊕ τ → Fin p) → Ω), ∀ c (g : I → R),
      C (c • ∏ i, ι i (g i)) = ∑ Γ, w c Γ • ∏ i, ι i (C' (u (Γ i) • g i)) := by
  refine ⟨fun c Γ => if ∀ i : I × τ, (Γ i.1 (.inr i.2)).1 + 1 = p then C₀ (c * ∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) else 0,
    fun γ => ∏ l, t l ^ (γ (.inl l)).rev.1, fun c g => ?_⟩
  choose h e using fun i => hR.gen (g i)
  have : ∏ i, ι i (g i) = ∑ Γ : I → σ ⊕ τ → Fin p, (∏ i, ι i (h i (Γ i))) ^ p * ((∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) •
      ∏ i : I × τ, ι i.1 (y i.2) ^ (Γ i.1 (.inr i.2)).1) := by
    simp only [e, map_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    simp [Fintype.prod_sum_type, Fintype.prod_prod_type, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [this, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [← mul_smul_comm, smul_smul, hL.lin, exists_iterate_close_to_constant h₀ hL _ fun i => Γ i.1 (.inr i.2)]
  beta_reduce
  split_ifs with q
  · rw [mul_comm, Algebra.smul_def]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ ?_)
    have : ∀ l, (Γ i (.inr l)).rev.1 = 0 := fun l => by have := q (i, l); simp only [Fin.val_rev] at *; omega
    rw [← hR.exists_nonzero_coeff_expansion (h i) (Γ i), ← e i, Algebra.smul_def]
    simp [Fintype.prod_sum_type, this, -Fin.val_rev]
  · simp
end
theorem prod_pow_mem_submodule_pow_of_one_mem_1 {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] {T : Submodule k L} (o : 1 ∈ T) {t : ι → L} (h : ∀ i, t i ∈ T)
    {p : ℕ} (γ : ι → Fin p) : ∏ i, t i ^ (γ i).1 ∈ T ^ (Fintype.card ι * (p - 1)) := by
  rw [pow_mul', ← Finset.card_univ, ← Finset.prod_const]
  refine prod_mem_prod_of_mem fun i => ?_
  have := mul_mem_mul (pow_mem_pow T (h i) (γ i).1) (pow_mem_pow T o (p - 1 - (γ i).1))
  rwa [one_pow, mul_one, ← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (γ i).2)] at this
theorem uniform_valuation_descent_condition : UniformBounds_1.valuation_descent_condition_21 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ f hR Θ F r1 L I _ _ _ _ _ _ ι C' int_109
  have hC : CartierOperatorData p (Sum.elim (algebraMap Ω L ∘ t) fun i : I × κ => ι i.1 (y i.2)) C' := int_109
  obtain ⟨C₀, h₀⟩ := valuation_extension_condition_holds_3 p k Ω _ _ _ hp f₀
  obtain ⟨w, u, st⟩ := exists_cartier_decomposition h₀ hR hC
  have one : ∏ i, Θ.map (ι i).toLinearMap ≤ FermionicVacuumRelations C' (∏ i, F.map (ι i).toLinearMap) := nonarchimedean_prod_bound fun g hg c => by
    choose g' m' e' using hg
    obtain rfl := funext e'
    change C' (c • ∏ i, ι i (g' i)) ∈ _
    rw [st]
    exact sum_mem fun Γ _ => smul_mem _ _ (prod_mem_prod_of_mem fun i => mem_map_of_mem (r1 _ (smul_mem _ _ (m' i))))
  have one' : ∀ x ∈ ∏ i, Θ.map (ι i).toLinearMap, C' x ∈ ∏ i, F.map (ι i).toLinearMap := fun x hx => by
    have : C' ((1 : Ω) • x) ∈ _ := one hx 1
    rwa [one_smul] at this
  refine ⟨one', fun G r2 product_coordinate_model_of_automorphic_norm => ?_⟩
  obtain ⟨T, eT⟩ : ∃ T, T = span k (insert 1 (Set.range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← eT]
  have bilinear_mem_shifted_stage : ValuedFieldExtensions_3.DifferentialGeneratingSystem.PrimeExponentSplitting.map_aeval_eq_zero_of_ker_le Ω G = ∏ i, Θ.map (ι i).toLinearMap := product_coordinate_model_of_automorphic_norm
  have h_loc_15320 : ValuedFieldExtensions_3.DifferentialGeneratingSystem.PrimeExponentSplitting.map_aeval_eq_zero_of_ker_le Ω T = 1 := by
    rw [eT, extend_scalars_span]
    refine le_antisymm (span_le.2 ?_) (one_le.2 (subset_span (.inl rfl)))
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [one_le.1 le_rfl, mem_one.2 ⟨_, rfl⟩]
  refine le_antisymm (span_le.2 ?_) (nonarchimedean_prod_bound fun g hg => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have : x ∈ ValuedFieldExtensions_3.DifferentialGeneratingSystem.PrimeExponentSplitting.map_aeval_eq_zero_of_ker_le Ω (T ^ (Fintype.card τ * (p - 1)) * G) := subset_span hx
    rw [map_mul, map_pow, h_loc_15320, one_pow, one_mul, bilinear_mem_shifted_stage] at this
    exact one' x this
  choose h mul_height_le_exp_of_log_height common_divisor_coordinates using hg
  obtain rfl := funext common_divisor_coordinates
  choose g scaled_observable_preserves_invariant_tensors eg using fun i => r2 _ (mul_height_le_exp_of_log_height i)
  have lo : ValuedFieldExtensions_3.DifferentialGeneratingSystem.PrimeExponentSplitting.map_aeval_eq_zero_of_ker_le Ω G ≤ FermionicVacuumRelations C' (span Ω (C' '' (T ^ (Fintype.card τ * (p - 1)) * G :))) := span_le.2 fun x hx c => by
    obtain ⟨v, rfl⟩ := h₀.gen c
    simp only [Algebra.smul_def, map_sum, Finset.sum_mul, map_mul, map_pow, map_prod, mul_assoc, hC.lin]
    refine sum_mem fun γ _ => Algebra.smul_def (v γ) (C' _) ▸ smul_mem _ _ (subset_span ⟨_, mul_mem_mul ?_ hx, rfl⟩)
    exact prod_pow_mem_submodule_pow_of_one_mem_1 (T := T) (t := fun i => algebraMap Ω L (t i)) (eT ▸ subset_span (.inl rfl)) (fun i => eT ▸ subset_span (.inr ⟨i, rfl⟩)) γ
  have p0 := hp.pos
  have shifted_commutator_sandwich_eq_zero := lo (bilinear_mem_shifted_stage ▸ prod_mem_prod_of_mem fun i => mem_map_of_mem (scaled_observable_preserves_invariant_tensors i)) (∏ i, t i ^ (p - 1))
  have mul_106 := st (∏ i, t i ^ (p - 1)) fun i => h i ^ p * ∏ l, y l ^ (p - 1)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := exists_iterate_close_to_constant h₀ hC (∏ i, t i ^ (p - 1)) fun _ => ⟨p - 1, by omega⟩
  rw [if_pos fun _ => Nat.sub_add_cancel p0, (h₀.mon fun _ => ⟨p - 1, by omega⟩).trans (if_pos fun _ => Nat.sub_add_cancel p0), map_one,
    Fintype.prod_prod_type] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  simp only [← mul_smul_comm, hR.lin, mul_comm (h _), ← eg, ← st] at mul_106
  simp only [map_mul, map_pow, map_prod, Finset.prod_mul_distrib] at mul_106
  rw [Finset.prod_pow _ p, ← mul_smul_comm, hC.lin, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_one] at mul_106
  exact mul_106 ▸ shifted_commutator_sandwich_eq_zero
end UniformBounds_1.FiniteAlgebraModels
