import P.WeightedCoordinateMemSubspace_M88237

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem galois_rank_estimate (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => τ l + δ) a = finrank_adjoin_le_card_of_galois_labels p τ a + δ * finrank_adjoin_le_card_of_galois_labels p 1 a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

private theorem ev_eq_of_truncate_eq {p : ℕ} {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    {z z' : WittCoordinateLift p ι S} (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' :=
  MvPolynomial.algHom_ext fun v => by simpa [ev] using h v.1.1 v.1.2 v.2

private theorem comp_witt_eval {p : ℕ} [Fact p.Prime] {K ι S S' : Type} [Field K] [CommRing S]
    [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ) (ψ : S →ₐ[K] S') (z : WittCoordinateLift p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) =
      ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) :=
  MvPolynomial.algHom_ext fun v => by simp [ev]

private theorem weight_filtration_matrix_substitution (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (κ : Type)
    (d n k : ℕ) (e : Fin d → Fin d → WittVector p K) {P : Pol_101 K (fun _ : κ × Fin d => n)}
    (hP : P ∈ weighted_polynomial_submodule_1 p (fun _ : κ × Fin d => n) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ × Fin d => n) K 1 k) :
    polynomial_coordinate_endomorphism p K κ d n e P ∈
      weighted_polynomial_submodule_1 p (fun _ : κ × Fin d => n) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ × Fin d => n) K 1 k := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hP
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd := transformed_monomial_mem_weighted_subspace p K κ d n e (fun _ => 1) a
  rw [weighted_polynomial_subspace, mem_restrictSupport_iff] at hd
  have exists_weighted_homogeneous_monic_relation : ∀ b ∈ (polynomial_coordinate_endomorphism p K κ d n e (monomial a 1)).support,
      finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) b = finrank_adjoin_le_card_of_galois_labels p 1 a := fun b hb => hd hb
  refine Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 b
    exact (exists_weighted_homogeneous_monic_relation b hb).ge.trans' (h1 ha)
  · change finrank_adjoin_le_card_of_galois_labels p 1 b ≤ k
    exact (exists_weighted_homogeneous_monic_relation b hb).le.trans (h2 ha)

theorem coordinate_lift_compatibility_1 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ κ' φ : Type}
    {n k k' s : ℕ} {ψ : Pol_101 K (fun _ : ν => n) →ₐ[K] Pol_101 K (fun _ : ν => n)}
    {r : WittCoordinateLift p κ (Pol_101 K fun _ : ν => n)} {r' : WittCoordinateLift p κ' (Pol_101 K fun _ : ν => n)} {τ τ' : ν → ℝ}
    {γ γ' : ℕ → ℝ} {U U' : ℕ → φ → Pol_101 K fun _ : ν => n}
    (hD : (weight_filtration_1 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weight_filtration_1 p (fun _ : ν => n) K 1 k')
    (hB : ∀ j < s, (weight_filtration_1 p (fun _ : ν => n) K 1 k ⊓ weight_filtration_1 p (fun _ : ν => n) K τ (γ j)).map
      ψ.toLinearMap ≤ weight_filtration_1 p (fun _ : ν => n) K 1 k' ⊓ weight_filtration_1 p (fun _ : ν => n) K τ' (γ' j))
    (h0 : (w_arith.associated_submodule_2 p K n k r).map ψ.toLinearMap ≤ w_arith.associated_submodule_2 p K n k' r')
    (hU : ∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) :
    (w_arith.null p K n k r τ γ U s).map ψ.toLinearMap ≤ w_arith.null p K n k' r' τ' γ' U' s := by
  suffices ∀ j ≤ s,
      (w_arith.null p K n k r τ γ U j).map ψ.toLinearMap ≤ w_arith.null p K n k' r' τ' γ' U' j
      from
    this s le_rfl
  intro j hj
  induction j with
  | zero => simp [w_arith.null]
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    rw [w_arith.null, w_arith.null, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf (hB j hj) ?_))
    refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
    have hlo_136 : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hU j hj f
    exact mul_le_mul' (sup_le_sup (sup_le_sup hlo_136 h0) ih) hD

theorem weighted_filtration_inclusion (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ)
    (τ : ν → ℝ) {δ : ℝ} (γ : ℝ) (hδ : 0 ≤ δ) :
    weight_filtration_1 p (fun _ : ν => n) K 1 k ⊓ weight_filtration_1 p (fun _ : ν => n) K τ γ ≤
      weight_filtration_1 p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k) := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hQ
  rw [mem_iff_support_weight_le] at h1 h2 ⊢
  intro a ha
  rw [galois_rank_estimate]
  linarith [mul_le_mul_of_nonneg_left (h1 a ha) hδ, h2 a ha]

theorem witt_coordinate_lift_comparison (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ : Type}
    {d n : ℕ} (k : ℕ) (ψ : Pol_101 K (fun _ : ν => n) →ₐ[K] Pol_101 K (fun _ : ν => n))
    (e : Fin d → Fin d → WittVector p K) (r r' : WittCoordinateLift p (κ × Fin d) (Pol_101 K fun _ : ν => n))
    (h : ∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* Pol_101 K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) :
    (w_arith.associated_submodule_2 p K n k r).map ψ.toLinearMap ≤ w_arith.associated_submodule_2 p K n k r' := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨polynomial_coordinate_endomorphism p K κ d n e P, weight_filtration_matrix_substitution p κ d n k e hP, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, eval_comp_coordinate_endomorphism, ← AlgHom.comp_apply, comp_witt_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq n fun l j hj => ?_) P
  rw [MvPolynomial.algebraMap_eq]
  exact (h l.1 l.2 j hj).symm

end ExplicitBounds_1.ArithmeticCoefficients
