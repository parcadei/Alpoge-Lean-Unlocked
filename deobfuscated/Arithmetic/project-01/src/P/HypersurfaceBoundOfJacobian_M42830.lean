import P.DerivationEmbeddingInvariance_M42459
import P.AnalyticActionHypotheses_M12672
import P.MemRangeOfFixedByAut_M50096
import P.ExistsIntermediateFieldWithIndepGenera_M79215
set_option autoImplicit false

namespace CanonicalHeights_1.P
open int_106 DualLieFrames.T ComplexArithmetic.K
theorem NaturalScalarFamilyCondition.lattice_product_comparison {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (valuation_bound_polynomial_eval : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w)) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) AnalyticActionHypotheses), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (satisfies_polynomial_system (e.comp (algebraMap AnalyticActionHypotheses Alg_100)) S P ↔ ∃ z ∈ (Set.univ : Set (Fin g → ℂ)), ∀ j, ∃ c : ℂ, P j = c • f j z) := by
  obtain ⟨n, Λ', F, le, T⟩ := B.proj_comp_smul_add
  obtain ⟨⟨C, cp, hC⟩, de⟩ := NaturalScalarFamilyCondition.exists_kernel_vector_or_bounded_multiplier B.exists_kernel_vector_or_bounded_multiplier.2
  have ana_103 : ∀ j, AnalyticOnNhd ℂ (f j) Set.univ := fun j => analytic_on_nhd_of_differentiable_on_1 isOpen_univ (d j).differentiableOn
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  have co : AnalyticFamilyOnDomain (J := Unit) (ι := fun _ => Fin n) Set.univ fun _ => F := ⟨isOpen_univ, isPreconnected_univ, fun _ => analytic_on_nhd_of_differentiable_on_1 isOpen_univ T.diff.differentiableOn, fun z _ _ => T.ne z,
    ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun _ => pr z w h.2⟩⟩, fun z _ t h => (h ()).elim fun c q => T.scalar_eq_zero_of_tangent_relation z t c q⟩
  obtain ⟨S, hS⟩ := co.uniform_bound_of_compact_cover ana_103 (fun z _ => ne z) ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun j => by
    have := valuation_bound_polynomial_eval _ h.2 w j
    rwa [add_sub_cancel] at this, fun _ => pr z w h.2⟩⟩
  exact satisfies_polynomial_system.hypersurface_bound_of_jacobian ana_103 (fun z _ => ne z) hS e (T := {z | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ}) (Set.subset_univ _)
    (fun φ a h z _ => congrFun ((continuousOn_univ.1 a.continuousOn).ext_on de continuous_const h) z) fun z ⟨n, a, b⟩ => al z n a b

theorem NaturalScalarFamilyCondition.conj {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (valuation_bound_polynomial_eval : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w))
    (σ : ℂ →+* ℂ) (s : σ.comp e = e) (z : Fin g → ℂ) : ∃ w, ∀ j, ∃ c : ℂ, (fun i => σ (f j z i)) = c • f j w := by
  obtain ⟨S, hS⟩ := NaturalScalarFamilyCondition.lattice_product_comparison B e d ne valuation_bound_polynomial_eval al
  have k := (satisfies_polynomial_system.map σ).2 ((hS (fun j => f j z) (ne z)).2 ⟨z, trivial, fun j => ⟨1, (one_smul _ _).symm⟩⟩)
  rw [← RingHom.comp_assoc, s] at k
  exact ((hS _ fun j o => ne z j (funext fun i => (map_eq_zero σ).1 (congrFun o i))).1 k).imp fun _ h => h.2

theorem hypersurface_bound_of_jacobian : CanonicalHeights_1.alg_of_size_of_invariant_siegel_quot := by
  intro g G _ e Λ u B I I' h_loc_6440 h_arg_8673 H H' ϑ h_loc_19482 y t t' ne hy inj al z a m
  have valuation_bound_polynomial_eval : ∀ l ∈ Λ, ∀ z, (∃ c : ℂ, ϑ (z + l) = c • ϑ z) ∧ ∃ c : ℂ, h_loc_19482 (z + l) = c • h_loc_19482 z := fun l q z =>
    ⟨(t.eve_101 l q).elim fun _ h => ⟨_, h.2 z⟩, (t'.eve_101 l q).elim fun _ h => ⟨_, h.2 z⟩⟩
  have exists_uniform_fixed_space_bounds : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → (∃ (c : ℂ) (w : I → Q), ϑ z = c • (e ∘ w)) ∧ ∃ (c : ℂ) (w : I' → Q), h_loc_19482 z = c • (e ∘ w) := fun z n p q =>
    ⟨(B.tor z n p q).elim fun a h => (hy z a h).imp fun _ r => ⟨y a, r⟩, al z n p q⟩
  obtain ⟨c₀, h₀⟩ := hy z a m
  refine NaturalScalarFamilyCondition.exists_intermediate_field_with_indep_generators (fun x h => ComplexArithmetic.K.mem_range_of_fixed_by_aut_1 1 e.fieldRange h) (ne z).2 fun σ s => ?_
  obtain ⟨w, h⟩ := @NaturalScalarFamilyCondition.conj g G Bool _ _ (@Bool.rec (fun _ => Type) I I') (@Bool.rec (fun b => Fintype (@Bool.rec (fun _ => Type) I I' b)) h_loc_6440 h_arg_8673) Λ u B e
    (@Bool.rec (fun b => (Fin g → ℂ) → @Bool.rec (fun _ => Type) I I' b → ℂ) ϑ h_loc_19482) (Bool.forall_bool.2 ⟨t.diff, t'.diff⟩) (fun z => Bool.forall_bool.2 (ne z))
    (fun l q z => Bool.forall_bool.2 (valuation_bound_polynomial_eval l q z)) (fun z n p q => Bool.forall_bool.2 (exists_uniform_fixed_space_bounds z n p q)) σ s z
  obtain ⟨c, p⟩ : ∃ c : ℂ, (fun i => σ (ϑ z i)) = c • ϑ w := h false
  obtain ⟨c', p'⟩ : ∃ c : ℂ, (fun i => σ (h_loc_19482 z i)) = c • h_loc_19482 w := h true
  obtain ⟨c'', q⟩ := (valuation_bound_polynomial_eval _ (neg_mem (inj z w _ (NaturalScalarFamilyCondition.adjoin_generator_comparison s (ne z).1 h₀ p))) z).2
  rw [neg_sub, add_sub_cancel] at q
  exact ⟨c' * c'', p'.trans (by rw [q, smul_smul])⟩
end CanonicalHeights_1.P
