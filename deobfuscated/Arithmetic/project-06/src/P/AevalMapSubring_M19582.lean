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

theorem finite_weight_le (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  binary_polynomial_values.finite_place_minor_bound hw T

theorem special_linear_count_lower_bound (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := binary_polynomial_values.weighted_simplex_card_bound hw Finset.univ T hT
  rw [binary_polynomial_values.weighted_support_univ, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem period_series_relation (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := binary_polynomial_values.weighted_ncard_le hw Finset.univ T hT
  rw [binary_polynomial_values.weighted_support_univ, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def aeval_map_subring (v : RelationTerm dep) : RelationTerm dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_map_subring_involutive (v : RelationTerm dep) : aeval_map_subring (aeval_map_subring v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem weight_map_domain_2 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem weighted_value_map_domain (ω : ι → ℝ) (a : Mat_100 dep) : weighted_span_value p ω (a.mapDomain aeval_map_subring) = finrank_adjoin_le_card_of_galois_labels p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (weight_map_domain_2 _ aeval_map_subring a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have wed_100 : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [wed_100, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_span_count_comparison (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : Mat_100 dep | P (finrank_adjoin_le_card_of_galois_labels p ω a) (finrank_adjoin_le_card_of_galois_labels p ω' a)}.ncard = {a : Mat_100 dep | P (weighted_span_value p ω a) (weighted_span_value p ω' a)}.ncard := by
  have hinv : ∀ a : Mat_100 dep, (a.mapDomain aeval_map_subring).mapDomain aeval_map_subring = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (aeval_map_subring ∘ aeval_map_subring : RelationTerm dep → RelationTerm dep) = id from funext aeval_map_subring_involutive, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain aeval_map_subring) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, weighted_value_map_domain] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain aeval_map_subring, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← weighted_value_map_domain, hinv] using hb

private theorem finrank_restrict_support_eq_ncard {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem restrict_support_inf {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem finite_bounded_adjoint_span_1 (N : ℝ) : {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.Finite :=
  (finite_bounded_adjoint_span (p := p) N).subset fun a (ha : finrank_adjoin_le_card_of_galois_labels p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_integral_polynomial (N : ℝ) (M : Submodule K (Pol_101 K dep)) :
    Module.finrank K ↥(uniform_projective_property p dep K N ⊓ M) + Module.finrank K (exists_bounded_integral_polynomial p dep K N M) = Module.finrank K (uniform_projective_property p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem bounded_polynomial_finrank {N : ℝ} {M : Submodule K (Pol_101 K dep)} {s : Set (Mat_100 dep)}
    (h : Module.finrank K ↥(uniform_projective_property p dep K N ⊓ M) = Module.finrank K ↥(uniform_projective_property p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (exists_bounded_integral_polynomial p dep K N M) = ({a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N} \ s).ncard := by
  have h₁ := finrank_integral_polynomial (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (finite_bounded_adjoint_span_1 (p := p) (dep := dep) N)
  have h₃ : uniform_projective_property p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N} ∩ s) :=
    restrict_support_inf _ _
  have h₄ : Module.finrank K (uniform_projective_property p dep K N) = {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.ncard := finrank_restrict_support_eq_ncard _
  rw [h, h₃, h₄, finrank_restrict_support_eq_ncard] at h₁
  omega

private theorem finrank_inf_of_inverse_maps {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem finrank_inf_eval (N : ℝ) (y : WittCoordinateLift p ι K) (M : Submodule K (Pol_101 K dep)) :
    Module.finrank K ↥(uniform_projective_property p dep K N ⊓ M.comap (trdeg_of_independent_coordinate_polynomials dep K y).toLinearMap) = Module.finrank K ↥(uniform_projective_property p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : WittCoordinateLift p ι K), z + z' = 0 → ∀ Q, trdeg_of_independent_coordinate_polynomials dep K z (trdeg_of_independent_coordinate_polynomials dep K z' Q) = Q := fun z z' h Q => by
    rw [← period_uniformization_add, h, period_action_zero, AlgHom.id_apply]
  exact finrank_inf_of_inverse_maps (g := (trdeg_of_independent_coordinate_polynomials dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => weight_filtration_preserved (fun _ => zero_le_one) y)
    (fun _ => weight_filtration_preserved (fun _ => zero_le_one) (-y)) M

theorem finrank_weight_filtration_eq_card (N : ℝ) :
    Module.finrank K (weight_filtration p dep K 1 N) = {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.ncard :=
  finrank_restrict_support_eq_ncard _

theorem relation_card_eq_witness_card (N : ℝ) :
    Module.finrank K (height_parameter_space p dep K N) = {a : Mat_100 dep | weighted_span_value p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrank_weight_filtration_eq_card]
  exact weighted_span_count_comparison 1 1 fun x _ => x < N

theorem weighted_span_cardinality_bound (N : ℝ) (y : WittCoordinateLift p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (exists_bounded_integral_polynomial p dep K N (weight_filtration_submodule dep K y ω θ)) =
      {a : Mat_100 dep | weighted_span_value p 1 a < N ∧ weighted_span_value p ω a ≤ θ}.ncard := by
  refine (bounded_polynomial_finrank (s := {a | θ < finrank_adjoin_le_card_of_galois_labels p ω a}) (finrank_inf_eval N y _)).trans ?_
  rw [← weighted_span_count_comparison 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem weighted_span_card_bound (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (exists_bounded_integral_polynomial p dep K N (weight_filtration p dep K τ γ)) =
      {a : Mat_100 dep | weighted_span_value p 1 a < N ∧ γ ≤ weighted_span_value p τ a}.ncard := by
  refine (bounded_polynomial_finrank (s := {a | finrank_adjoin_le_card_of_galois_labels p τ a < γ}) rfl).trans ?_
  rw [← weighted_span_count_comparison 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem volume_lower_bound_of_card_le {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (RelationTerm dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (RelationTerm dep) * Module.finrank K (height_parameter_space p dep K N) ≤
      Module.finrank K (weight_filtration p dep K 1 (θ * N)) := by
  let w : RelationTerm dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * exists_monic_division_degree_bound p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (monic_division_degree_bound_pos v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (relation_term_degree_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (RelationTerm dep) / ((Fintype.card (RelationTerm dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.ncard ≤ {a : Mat_100 dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : finrank_adjoin_le_card_of_galois_labels p 1 a < N) => ha.le) (finite_weight_le hw N)
    refine (Nat.cast_le.mpr h₁).trans ((period_series_relation hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrank_weight_filtration_eq_card, finrank_weight_filtration_eq_card]
  refine le_trans ?_ (special_linear_count_lower_bound hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end Ari_102.Pri_101.PolynomialElimination_2
