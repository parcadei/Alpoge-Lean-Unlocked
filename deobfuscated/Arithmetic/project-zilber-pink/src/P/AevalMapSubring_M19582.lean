module
public import P.MemIffSupportWeightLe_M28137
public import P.LocalSqErrorCutoffEstimate_M62496
import P.HomogeneousSystemOfIntegralExtension_M66337

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

private theorem factorial_exponential_estimate (hw : ∀ v, 0 < w v) : (0 : ℝ) < (Fintype.card σ).factorial * ∏ v, w v :=
  mul_pos (by exact_mod_cast Nat.factorial_pos _) (Finset.prod_pos fun v _ => hw v)

theorem finite_weight_le (hw : ∀ v, 0 < w v) (T : ℝ) :
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  binary_polynomial_values.finite_place_minor_bound hw T

theorem special_linear_count_lower_bound (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have h := binary_polynomial_values.weighted_simplex_card_bound hw Finset.univ T hT
  rw [binary_polynomial_values.weighted_support_univ, Finset.card_univ] at h
  rwa [div_le_iff₀ (factorial_exponential_estimate hw), mul_comm]

theorem period_series_relation (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have h := binary_polynomial_values.weighted_ncard_le hw Finset.univ T hT
  rw [binary_polynomial_values.weighted_support_univ, Finset.card_univ] at h
  rwa [le_div_iff₀ (factorial_exponential_estimate hw), mul_comm]

end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

def aeval_map_subring (v : RelationTerm dep) : RelationTerm dep :=
  ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_map_subring_involutive (v : RelationTerm dep) : aeval_map_subring (aeval_map_subring v) = v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  exact Subtype.ext (by simp only [aeval_map_subring, Prod.mk.injEq, true_and]; omega)

private theorem weight_map_domain_2 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) := by
  rw [Finsupp.mapDomain, map_finsuppSum]
  simp [Finsupp.weight_single]

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_prime_factorization (ω : ι → ℝ) (v : RelationTerm dep) :
    ω (aeval_map_subring v).1.1 / (p : ℝ) ^ (aeval_map_subring v).1.2 = ω v.1.1 * exists_monic_division_degree_bound p v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1 - k) * (p : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [aeval_map_subring, exists_monic_division_degree_bound, e]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem weighted_value_map_domain (ω : ι → ℝ) (a : Mat_100 dep) :
    weighted_span_value p ω (a.mapDomain aeval_map_subring) = finrank_adjoin_le_card_of_galois_labels p ω a := by
  rw [weighted_span_value, weight_map_domain_2, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v _ => by rw [weighted_prime_factorization]

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_span_count_comparison (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : Mat_100 dep | P (finrank_adjoin_le_card_of_galois_labels p ω a) (finrank_adjoin_le_card_of_galois_labels p ω' a)}.ncard =
      {a : Mat_100 dep | P (weighted_span_value p ω a) (weighted_span_value p ω' a)}.ncard := by
  have hff : ∀ a : Mat_100 dep, (a.mapDomain aeval_map_subring).mapDomain aeval_map_subring = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show aeval_map_subring ∘ aeval_map_subring = id from funext aeval_map_subring_involutive, Finsupp.mapDomain_id]
  have e : {a : Mat_100 dep | P (finrank_adjoin_le_card_of_galois_labels p ω a) (finrank_adjoin_le_card_of_galois_labels p ω' a)} =
      (·.mapDomain aeval_map_subring) ⁻¹' {a | P (weighted_span_value p ω a) (weighted_span_value p ω' a)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, weighted_value_map_domain]
  rw [e, Set.ncard_preimage_of_injective_subset_range (Function.LeftInverse.injective hff)
    fun a _ => ⟨_, hff a⟩]

private theorem finrank_restrict_support_eq_ncard {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard := by
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K s), Nat.card_coe_set_eq]

private theorem restrict_support_inf {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) := by
  ext Q
  simp only [Submodule.mem_inf, mem_restrictSupport_iff, Set.subset_inter_iff]

omit [DecidableEq ι] in
private theorem finite_bounded_adjoint_span_1 (N : ℝ) : {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.Finite :=
  (finite_bounded_adjoint_span (p := p) N).subset fun _ (ha : finrank_adjoin_le_card_of_galois_labels p 1 _ < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_integral_polynomial (N : ℝ) (M : Submodule K (Pol_101 K dep)) :
    Module.finrank K ↥(uniform_projective_property p dep K N ⊓ M) + Module.finrank K (exists_bounded_integral_polynomial p dep K N M) =
      Module.finrank K (uniform_projective_property p dep K N) := by
  have hc : M.comap (uniform_projective_property p dep K N).subtype = (uniform_projective_property p dep K N ⊓ M).comap (uniform_projective_property p dep K N).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [exists_bounded_integral_polynomial, ← Subspace.finrank_add_finrank_dualAnnihilator_eq (M.comap (uniform_projective_property p dep K N).subtype)]
  congr 1; rw [hc]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm

omit [DecidableEq ι] in
private theorem bounded_polynomial_finrank {N : ℝ} {M : Submodule K (Pol_101 K dep)} {s : Set (Mat_100 dep)}
    (h : Module.finrank K ↥(uniform_projective_property p dep K N ⊓ M) =
      Module.finrank K ↥(uniform_projective_property p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (exists_bounded_integral_polynomial p dep K N M) = ({a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N} \ s).ncard := by
  have h1 := finrank_integral_polynomial (p := p) N M
  have h2 : Module.finrank K ↥(uniform_projective_property p dep K N) = {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.ncard :=
    finrank_restrict_support_eq_ncard _
  have h3 : Module.finrank K ↥(uniform_projective_property p dep K N ⊓ restrictSupport K s) =
      ({a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N} ∩ s).ncard := by
    rw [uniform_projective_property, weight_filtration, restrict_support_inf, finrank_restrict_support_eq_ncard]
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N} s
    (finite_bounded_adjoint_span_1 N)
  omega

private theorem finrank_inf_of_inverse_maps {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap g f (LinearMap.ext hgf) (LinearMap.ext hfg)
  have hm : (U ⊓ M).map (e : V →ₗ[K] V) = U ⊓ M.comap f := by
    ext x
    rw [Submodule.mem_map_equiv]
    exact ⟨fun h => ⟨hgf x ▸ hg _ h.1, h.2⟩, fun h => ⟨hf x h.1, h.2⟩⟩
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem finrank_inf_eval (N : ℝ) (y : WittCoordinateLift p ι K) (M : Submodule K (Pol_101 K dep)) :
    Module.finrank K ↥(uniform_projective_property p dep K N ⊓ M.comap (trdeg_of_independent_coordinate_polynomials dep K y).toLinearMap) =
      Module.finrank K ↥(uniform_projective_property p dep K N ⊓ M) := by
  have h1 : ∀ z : WittCoordinateLift p ι K, ∀ Q, trdeg_of_independent_coordinate_polynomials dep K z (trdeg_of_independent_coordinate_polynomials dep K (-z) Q) = Q := fun z Q => by
    rw [← period_uniformization_add, add_neg_cancel, period_action_zero, AlgHom.id_apply]
  have hnn : ∀ l, (0 : ℝ) ≤ (1 : ι → ℝ) l := fun _ => zero_le_one
  refine finrank_inf_of_inverse_maps (g := (trdeg_of_independent_coordinate_polynomials dep K (-y)).toLinearMap) (h1 y) (fun Q => ?_)
    (fun _ => weight_filtration_preserved hnn y) (fun _ => weight_filtration_preserved hnn (-y)) M
  have h2 := h1 (-y) Q
  rw [neg_neg] at h2
  exact h2

theorem finrank_weight_filtration_eq_card (N : ℝ) :
    Module.finrank K (weight_filtration p dep K 1 N) = {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.ncard :=
  finrank_restrict_support_eq_ncard _

theorem relation_card_eq_witness_card (N : ℝ) :
    Module.finrank K (height_parameter_space p dep K N) = {a : Mat_100 dep | weighted_span_value p 1 a < N}.ncard := by
  rw [show Module.finrank K (height_parameter_space p dep K N) = Module.finrank K (uniform_projective_property p dep K N) from
    Subspace.dual_finrank_eq, uniform_projective_property, finrank_weight_filtration_eq_card]
  exact weighted_span_count_comparison 1 1 fun x _ => x < N

theorem weighted_span_cardinality_bound (N : ℝ) (y : WittCoordinateLift p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (exists_bounded_integral_polynomial p dep K N (weight_filtration_submodule dep K y ω θ)) =
      {a : Mat_100 dep | weighted_span_value p 1 a < N ∧ weighted_span_value p ω a ≤ θ}.ncard := by
  rw [bounded_polynomial_finrank (M := weight_filtration_submodule dep K y ω θ) (s := {a | θ < finrank_adjoin_le_card_of_galois_labels p ω a})
    (finrank_inf_eval N y (weighted_polynomial_space p dep K ω θ))]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (weighted_span_count_comparison 1 ω fun x z => x < N ∧ z ≤ θ)

theorem weighted_span_card_bound (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (exists_bounded_integral_polynomial p dep K N (weight_filtration p dep K τ γ)) =
      {a : Mat_100 dep | weighted_span_value p 1 a < N ∧ γ ≤ weighted_span_value p τ a}.ncard := by
  rw [bounded_polynomial_finrank (M := weight_filtration p dep K τ γ) (s := {a | finrank_adjoin_le_card_of_galois_labels p τ a < γ}) rfl]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (weighted_span_count_comparison 1 τ fun x z => x < N ∧ γ ≤ z)

theorem volume_lower_bound_of_card_le {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N)
    (hb : (Fintype.card (RelationTerm dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (RelationTerm dep) * Module.finrank K (height_parameter_space p dep K N) ≤
      Module.finrank K (weight_filtration p dep K 1 (θ * N)) := by
  set w : RelationTerm dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * exists_monic_division_degree_bound p v
  have hw : ∀ v, 0 < w v := fun v => by simpa [w] using monic_division_degree_bound_pos (p := p) v
  have hs : 0 ≤ ∑ v, w v ∧ ∑ v, w v ≤ N := by
    refine ⟨Finset.sum_nonneg fun v _ => (hw v).le,
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simpa using hb)⟩
    simpa [w] using relation_term_degree_le_one (p := p) v
  have hA : (Module.finrank K (height_parameter_space p dep K N) : ℝ) ≤
      {a : Mat_100 dep | Finsupp.weight w a ≤ N}.ncard := by
    rw [show Module.finrank K (height_parameter_space p dep K N) = Module.finrank K (uniform_projective_property p dep K N) from
      Subspace.dual_finrank_eq, uniform_projective_property, finrank_weight_filtration_eq_card]
    exact_mod_cast Set.ncard_le_ncard (fun a (ha : finrank_adjoin_le_card_of_galois_labels p 1 a < N) => ha.le)
      (finite_weight_le hw N)
  rw [finrank_weight_filtration_eq_card]
  set b := Fintype.card (RelationTerm dep)
  have hc := (factorial_exponential_estimate hw).le
  calc _ ≤ (θ / 2) ^ b * ((2 * N) ^ b / (b.factorial * ∏ v, w v)) := by
        gcongr
        exact (hA.trans (period_series_relation hw hN.le)).trans (by gcongr <;> linarith)
    _ = (θ * N) ^ b / (b.factorial * ∏ v, w v) := by
        rw [mul_div_assoc', ← mul_pow]
        congr 2
        ring
    _ ≤ _ := special_linear_count_lower_bound hw (mul_pos hθ hN)

end Ari_102.Pri_101.PolynomialElimination_2
