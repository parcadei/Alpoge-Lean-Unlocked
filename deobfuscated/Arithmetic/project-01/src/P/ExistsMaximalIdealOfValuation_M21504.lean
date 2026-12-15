import P.DisjointAverageNormDistBounds_M97399
import P.MapAevalEqZeroOfKerLe_M73058
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem
open Submodule PrimeExponentSplitting
noncomputable section
theorem valuation_extension_condition_holds_3 : cartier_operator_data_existence := fun p k L σ _ _ _ _ _ _ _ z D hp F => by
  have := Fact.mk hp
  have := charP_of_injective_algebraMap (algebraMap k L).injective p
  have := F.sep
  let e := AddEquiv.ofBijective (exists_bounded_degree_map p z) ⟨bounded_degree_map_injective_of_dual_derivations F.dual, frobenius_monomial_map_surjective (k := k)⟩
  let t : σ → Fin p := fun _ => ⟨p - 1, Nat.sub_one_lt hp.ne_zero⟩
  have com_109 : ∀ h, e.symm (exists_bounded_degree_map p z h) = h := e.symm_apply_apply
  refine ⟨(Pi.evalAddMonoidHom _ t).comp e.symm.toAddMonoidHom, fun g => ⟨_, (e.apply_symm_apply g).symm⟩, fun a b => ?_, fun α => ?_⟩
  · obtain ⟨h, rfl⟩ := frobenius_monomial_map_surjective (k := k) (p := p) (z := z) b
    have : a ^ p * exists_bounded_degree_map p z h = exists_bounded_degree_map p z fun α => a * h α := (Finset.mul_sum ..).trans
      (Finset.sum_congr rfl fun α _ => by rw [mul_pow, mul_assoc])
    change e.symm _ t = a * e.symm _ t
    rw [this, com_109, com_109]
  · change e.symm _ t = _
    rw [← one_mul (∏ i, _), ← one_pow p, ← frobenius_monomial_map_single, com_109, Pi.single_apply, one_pow]
    have := hp.pos
    exact if_congr (funext_iff.trans (forall_congr' fun i => Fin.ext_iff.trans (by simp only [t]; omega))) rfl rfl
namespace CartierOperatorData
variable {L σ : Type} [Field L] [Fintype σ] [DecidableEq σ] {p : ℕ} {z : σ → L} {C : L →+ L} (h : CartierOperatorData p z C)
include h
theorem pol_100 (u : (σ → Fin p) → L) : C (∑ α, u α ^ p * ∏ i, z i ^ (α i).1) = ∑ α, u α * if ∀ i, (α i).1 + 1 = p then 1 else 0 := by
  simp only [map_sum, h.lin, h.mon]
theorem exists_dual_coordinate_expansion (α β : σ → Fin p) : C ((∏ i, z i ^ (α i).rev.1) * ∏ i, z i ^ (β i).1) = if β = α then 1 else 0 := by
  simp only [← Finset.prod_mul_distrib, ← pow_add]
  split_ifs with e
  · subst e
    exact (h.mon fun i => ⟨(β i).rev.1 + (β i).1, by rw [Fin.val_rev]; omega⟩).trans
      (if_pos fun i => by simp only [Fin.val_rev]; omega)
  · rw [split p, h.lin, h.mon fun i => ⟨_, Nat.mod_lt _ (α i).pos⟩, if_neg, mul_zero]
    refine fun q => e (funext fun i => Fin.ext ?_)
    have := q i
    have := (α i).2
    have := (β i).2
    simp only [Fin.val_rev] at *
    rcases le_or_gt (β i).1 (α i).1 with l | l
    · rw [Nat.mod_eq_of_lt (by omega)] at *; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at *; omega
theorem exists_nonzero_coeff_expansion (u : (σ → Fin p) → L) (α : σ → Fin p) : C ((∏ i, z i ^ (α i).rev.1) * ∑ β, u β ^ p * ∏ i, z i ^ (β i).1) = u α := by
  simp only [Finset.mul_sum, map_sum, mul_left_comm _ (u _ ^ p), h.lin, h.exists_dual_coordinate_expansion, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
end CartierOperatorData
theorem exists_maximal_ideal_of_valuation : iterate_continuity_condition := fun p K L σ _ _ _ _ _ α z C C' hp h h' => by
  have := Fact.mk hp
  letI := α.toAlgebra
  refine ⟨fun a => ?_, fun g => ?_⟩
  · obtain ⟨u, rfl⟩ := h.gen a
    have := h'.pol_100 (α ∘ u)
    rw [h.pol_100]
    simpa only [map_sum, map_mul, map_pow, map_prod, Function.comp, apply_ite α, map_one, map_zero] using this
  · obtain ⟨u, rfl⟩ := h'.gen g
    have e : ∀ (a : L) (β : σ → Fin p), Algebra.trace K L (a ^ p * ∏ i, (α ∘ z) i ^ (β i).1) =
        Algebra.trace K L a ^ p * ∏ i, z i ^ (β i).1 := fun a β => by
      rw [← trace_frobenius, mul_comm (Algebra.trace K L _), ← smul_eq_mul (∏ i, z i ^ (β i).1), ← map_smul, Algebra.smul_def, mul_comm, map_prod]
      simp only [map_pow]
      rfl
    rw [h'.pol_100]
    change Algebra.trace K L _ = C (Algebra.trace K L _)
    rw [map_sum, map_sum (Algebra.trace K L)]
    simp only [e]
    rw [h.pol_100]
    exact Finset.sum_congr rfl fun β _ => by split_ifs <;> simp
section
variable {Ω R L σ τ : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] {p m : ℕ} {t : σ → Ω} {C₀ : Ω →+ Ω} {C : L →+ L} (h₀ : CartierOperatorData p t C₀)
include h₀
theorem exists_iterate_close_to_constant {y : τ → L} (h : CartierOperatorData p (Sum.elim (algebraMap Ω L ∘ t) y) C) (c : Ω) (α : τ → Fin p) :
    C (c • ∏ i, y i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then algebraMap Ω L (C₀ c) else 0 := by
  obtain ⟨u, rfl⟩ := h₀.gen c
  have := fun γ => h.mon (Sum.elim γ α)
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.forall, Function.comp] at this
  rw [h₀.pol_100]
  simp only [Algebra.smul_def, map_sum, Finset.sum_mul, map_mul, map_pow, map_prod, mul_assoc, h.lin, this]
  split_ifs with q
  · exact Finset.sum_congr rfl fun γ _ => by simp [q, apply_ite (algebraMap Ω L)]
  · simp [q]
theorem star {y : τ → R} {C' : R →+ R} {ι : Fin m → R →ₐ[Ω] L} (hR : CartierOperatorData p (Sum.elim (algebraMap Ω R ∘ t) y) C')
    (hL : CartierOperatorData p (Sum.elim (algebraMap Ω L ∘ t) fun i : Fin m × τ => ι i.1 (y i.2)) C) :
    ∃ (w : Ω → (Fin m → σ ⊕ τ → Fin p) → Ω) (u : (σ ⊕ τ → Fin p) → Ω), ∀ c (g : Fin m → R),
      C (c • ∏ i, ι i (g i)) = ∑ Γ, w c Γ • ∏ i, ι i (C' (u (Γ i) • g i)) := by
  refine ⟨fun c Γ => if ∀ i : Fin m × τ, (Γ i.1 (.inr i.2)).1 + 1 = p then C₀ (c * ∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) else 0,
    fun γ => ∏ l, t l ^ (γ (.inl l)).rev.1, fun c g => ?_⟩
  choose h e using fun i => hR.gen (g i)
  have : ∏ i, ι i (g i) = ∑ Γ : Fin m → σ ⊕ τ → Fin p, (∏ i, ι i (h i (Γ i))) ^ p * ((∏ i, ∏ l, t l ^ (Γ i (.inl l)).1) •
      ∏ i : Fin m × τ, ι i.1 (y i.2) ^ (Γ i.1 (.inr i.2)).1) := by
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
omit h₀ in
def FermionicVacuumRelations (C : L →+ L) (Q : Submodule Ω L) : Submodule Ω L where
  carrier := {w | ∀ c : Ω, C (c • w) ∈ Q}
  add_mem' a b c := by rw [smul_add, map_add]; exact Q.add_mem (a c) (b c)
  zero_mem' c := by simp
  smul_mem' d w a c := by rw [smul_smul]; exact a _
end
theorem valuation_bound_of_derivation_stability : polynomial_atlas_analytic_regularity := by
  intro ν p a n hp k _ _ _ Ω Y R _ _ _ _ _ _ _ _ _ S ok rat L _ _ _ _ m ι l X s c j r C hC hX e le
  obtain ⟨⟨D₀, f₀⟩, -, D, f, -⟩ := ok.fr
  obtain ⟨C₀, h₀⟩ := valuation_extension_condition_holds_3 p k Ω _ _ _ hp f₀
  obtain ⟨C', hR⟩ := valuation_extension_condition_holds_3 p k R _ _ _ hp f
  obtain ⟨r1, r2⟩ := rat C' hR
  have := ok.tow.1
  rw [show S.z = Sum.elim (algebraMap Ω R ∘ S.t) fun i => algebraMap Y R (S.y i) from funext fun i => by
    rcases i with i | i
    exacts [(IsScalarTower.algebraMap_apply Ω Y R _).symm, rfl]] at hR
  obtain ⟨w, u, st⟩ := star h₀ hR hC
  obtain ⟨T, eT⟩ : ∃ T, T = span k (insert 1 (Set.range (algebraMap Ω L ∘ S.t))) := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = ∏ i, span k (Set.range (ι i ∘ X)) ^ (a * j) * span k (Set.range (ι i ∘ S.x)) ^ (a * r - (ν.κ + 1)) := ⟨_, rfl⟩
  have h_loc_16674 : S.G ι k X (ν.q * s) a ^ j * S.G ι k S.x (ν.q * r) (a * r - (ν.κ + 1)) = T ^ (ν.q * p) * B := by
    simp only [HeightGrowthBounds.G, mul_pow, ← pow_mul, ← Finset.prod_pow, eB, Finset.prod_mul_distrib, ← eT]
    rw [show ν.q * p = ν.q * s * j + ν.q * r by rw [e]; ring, pow_add, mul_mul_mul_comm]
  have bilinear_mem_shifted_stage : map_aeval_eq_zero_of_ker_le Ω B = ∏ i, (S.V ^ (a * p - (ν.κ + 1))).map (ι i).toLinearMap := by
    have : a * p = s * (a * j) + a * r := by rw [e]; ring
    rw [show a * p - (ν.κ + 1) = s * (a * j) + (a * r - (ν.κ + 1)) by omega, ← definable_exists_coordinates hX (by omega), eB, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_pow, extend_scalars_span, extend_scalars_span, Submodule.map_mul, Submodule.map_pow, Submodule.map_pow, HeightGrowthBounds.V, map_span, map_span,
      Set.range_comp, Set.range_comp]
    rfl
  have h_loc_15320 : map_aeval_eq_zero_of_ker_le Ω T = 1 := by
    rw [eT, extend_scalars_span]
    refine le_antisymm (span_le.2 ?_) (one_le.2 (subset_span (.inl rfl)))
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [one_le.1 le_rfl, mem_one.2 ⟨_, rfl⟩]
  rw [h_loc_16674]
  refine le_antisymm (span_le.2 ?_) (nonarchimedean_prod_bound fun g hg => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have : x ∈ map_aeval_eq_zero_of_ker_le Ω (T ^ (ν.q * p) * B) := subset_span hx
    rw [map_mul, map_pow, h_loc_15320, one_pow, one_mul, bilinear_mem_shifted_stage] at this
    refine one_smul Ω x ▸ nonarchimedean_prod_bound (U := FermionicVacuumRelations C _) (fun g hg c => ?_) this 1
    choose g' m' e' using hg
    obtain rfl := funext e'
    exact st c g' ▸ sum_mem fun Γ _ => smul_mem _ _ (prod_mem_prod_of_mem fun i => mem_map_of_mem (r1 _ (smul_mem _ _ (m' i))))
  choose h mul_height_le_exp_of_log_height common_divisor_coordinates using hg
  obtain rfl := funext common_divisor_coordinates
  choose g scaled_observable_preserves_invariant_tensors eg using fun i => r2 _ (mul_height_le_exp_of_log_height i)
  have lo : map_aeval_eq_zero_of_ker_le Ω B ≤ FermionicVacuumRelations C (span Ω (C '' (T ^ (ν.q * p) * B :))) := span_le.2 fun x hx c => by
    obtain ⟨v, rfl⟩ := h₀.gen c
    simp only [Algebra.smul_def, map_sum, Finset.sum_mul, map_mul, map_pow, map_prod, mul_assoc, hC.lin]
    refine sum_mem fun γ _ => Algebra.smul_def (v γ) (C _) ▸ smul_mem _ _ (subset_span ⟨_, mul_mem_mul ?_ hx, rfl⟩)
    simpa using prod_pow_mem_submodule_pow_of_one_mem_1 (T := T) (eT ▸ subset_span (.inl rfl)) (fun i => eT ▸ subset_span (.inr ⟨i, rfl⟩)) γ
  have p0 := hp.pos
  have shifted_commutator_sandwich_eq_zero := lo (bilinear_mem_shifted_stage ▸ prod_mem_prod_of_mem fun i => mem_map_of_mem (scaled_observable_preserves_invariant_tensors i)) (∏ i, S.t i ^ (p - 1))
  have mul_106 := st (∏ i, S.t i ^ (p - 1)) fun i => h i ^ p * ∏ l, algebraMap Y R (S.y l) ^ (p - 1)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := exists_iterate_close_to_constant h₀ hC (∏ i, S.t i ^ (p - 1)) fun _ => ⟨p - 1, by omega⟩
  rw [if_pos fun _ => Nat.sub_add_cancel p0, (h₀.mon fun _ => ⟨p - 1, by omega⟩).trans (if_pos fun _ => Nat.sub_add_cancel p0), map_one,
    Fintype.prod_prod_type] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  simp only [← mul_smul_comm, hR.lin, mul_comm (h _), ← eg, ← st] at mul_106
  simp only [map_mul, map_pow, map_prod, Finset.prod_mul_distrib] at mul_106
  rw [Finset.prod_pow _ p, ← mul_smul_comm, hC.lin, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_one] at mul_106
  exact mul_106 ▸ shifted_commutator_sandwich_eq_zero
end
end ValuedFieldExtensions_3.DifferentialGeneratingSystem
