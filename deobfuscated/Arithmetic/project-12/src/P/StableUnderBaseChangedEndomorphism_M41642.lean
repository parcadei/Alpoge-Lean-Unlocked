module

public import P.PolynomialAtlasHypotheses_M27062

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

theorem tensor_mem_place_subalgebra {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ Pol_101 s) (hx : x ∈ S) :
    r ⊗ₜ x ∈ place_subalgebra_1 s S := Submodule.subset_span ⟨r, x, hr, hx, rfl⟩

theorem tensor_span_mapping_criterion {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V) {s : OnePoint K}
    {S : Submodule K W} (h : ∀ r ∈ Pol_101 s, ∀ x ∈ S, f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ place_subalgebra_1 s S) : f w ∈ N := by
  have : place_subalgebra_1 s S ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨r, x, hr, hx, rfl⟩
    exact h r hr x hx
  exact this hw

theorem place_subalgebra_closed_under_scaling {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ Pol_101 s) {w}
    (hw : w ∈ place_subalgebra_1 s S) : r • w ∈ place_subalgebra_1 s S :=
  tensor_span_mapping_criterion (r • LinearMap.id) _ (fun _ hr' _ hx => tensor_mem_place_subalgebra (mul_mem hr hr') hx) hw

theorem base_change_mem_place_subalgebra {s : OnePoint K} {S S' : Submodule K W} (f : Module.End K W) (hf : ∀ x ∈ S, f x ∈ S')
    {w} (hw : w ∈ place_subalgebra_1 s S) : f.baseChange (RatFunc K) w ∈ place_subalgebra_1 s S' :=
  tensor_span_mapping_criterion _ _ (fun _ hr x hx => tensor_mem_place_subalgebra hr (hf x hx)) hw

def co (φ : Module.Dual K W) : RatFunc K ⊗[K] W →ₗ[RatFunc K] RatFunc K :=
  LinearMap.liftBaseChange (RatFunc K) (Algebra.linearMap K (RatFunc K) ∘ₗ φ)
theorem dual_evaluation_pure_tensor (φ : Module.Dual K W) (r : RatFunc K) (x : W) : co φ (r ⊗ₜ x) = φ x • r := by
  simp [co, RatFunc.smul_eq_C_mul, mul_comm]
theorem rat_linear_map_mem_lie_subalgebra {s : OnePoint K} {S : Submodule K W} (φ : Module.Dual K W) {w} (hw : w ∈ place_subalgebra_1 s S) :
    co φ w ∈ Pol_101 s :=
  tensor_span_mapping_criterion (co φ) (Subalgebra.toSubmodule (Pol_101 s))
    (fun r hr x _ => dual_evaluation_pure_tensor φ r x ▸ Submodule.smul_mem _ _ hr) hw
theorem fourier_coeff_sum_smul {J : Type} [Fintype J] (φ : Module.Dual K W) (f : J → K[X]) (x : J → W) :
    co φ (∑ j, cont_diff_and_polynomial_of_linear_generators (f j) ⊗ₜ x j) = cont_diff_and_polynomial_of_linear_generators (∑ j, φ (x j) • f j) := by
  simp only [map_sum, dual_evaluation_pure_tensor, Algebra.smul_def, map_mul]
  rfl

section Val
variable {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W}
theorem specializes_zero (c : K) : specializes_to c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
theorem specializes_to_add (h : specializes_to c w x) (h' : specializes_to c w' x') : specializes_to c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
theorem specializes_sum {J : Type} (s : Finset J) {w : J → RatFunc K ⊗[K] W} {x : J → W}
    (h : ∀ j ∈ s, specializes_to c (w j) (x j)) : specializes_to c (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specializes_zero c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact specializes_to_add (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem mem_place_subalgebra_of_specializes_to (h : specializes_to c w x) : w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K W) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact add_mem (tensor_mem_place_subalgebra (one_mem _) trivial) (place_subalgebra_closed_under_scaling (linear_factor_mem_finite_place c c) hu)
theorem specializes_to_polynomial_smul (p : K[X]) (h : specializes_to c w x) : specializes_to c (cont_diff_and_polynomial_of_linear_generators p • w) (p.eval c • x) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := p)
  have hp : cont_diff_and_polynomial_of_linear_generators p = RatFunc.C (p.eval c) + exists_universal_support_polynomial c * cont_diff_and_polynomial_of_linear_generators q := by
    rw [← transform_linear_factor, ← map_mul, ← hq, map_sub, RatFunc.algebraMap_C]; ring
  have hw := mem_place_subalgebra_of_specializes_to h
  obtain ⟨u, hu, e⟩ := h
  refine ⟨p.eval c • u + cont_diff_and_polynomial_of_linear_generators q • w, add_mem (Submodule.smul_mem _ _ hu) (place_subalgebra_closed_under_scaling (polynomial_mem_finite_point_atlas c q) hw), ?_⟩
  have hC : RatFunc.C (p.eval c) • w = p.eval c • w := algebraMap_smul (RatFunc K) (p.eval c) w
  rw [hp, add_smul, mul_smul, hC, smul_add, tmul_smul, ← add_assoc, smul_comm (exists_universal_support_polynomial c) (p.eval c), ← smul_add, ← e]
theorem specializes_to_pure_tensor (c : K) (p : K[X]) (x : W) : specializes_to c (cont_diff_and_polynomial_of_linear_generators p ⊗ₜ[K] x) (p.eval c • x) := by
  have := specializes_to_polynomial_smul p (⟨0, zero_mem _, by simp⟩ : specializes_to c ((1 : RatFunc K) ⊗ₜ[K] x) x)
  rwa [smul_tmul', smul_eq_mul, mul_one] at this
theorem specializes_to_zero (hw : w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K W)) : specializes_to c (exists_universal_support_polynomial c • w) 0 :=
  ⟨w, hw, by simp⟩
theorem specializes_base_change (f : Module.End K W) (h : specializes_to c w x) : specializes_to c (f.baseChange (RatFunc K) w) (f x) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, base_change_mem_place_subalgebra (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) hu,
    by rw [map_add, map_smul, LinearMap.baseChange_tmul]⟩
end Val

def CompatibleLieEmbedding (c : K) (z : ℤ → Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ (a : ℤ), ∃ r ∈ Pol_101 (c : OnePoint K), ∃ x ∈ z a, w = exists_universal_support_polynomial c ^ (-a) • r ⊗ₜ x}

section CompatibleLieEmbedding
variable {c : K} {z z' : ℤ → Submodule K W}
theorem scaled_tensor_mem_lie_embedding (a : ℤ) {r : RatFunc K} (hr : r ∈ Pol_101 (c : OnePoint K)) {x : W} (hx : x ∈ z a) :
    exists_universal_support_polynomial c ^ (-a) • r ⊗ₜ x ∈ CompatibleLieEmbedding c z := Submodule.subset_span ⟨a, r, hr, x, hx, rfl⟩
theorem scaled_element_mem_compatible_lattice (a : ℤ) {u} (hu : u ∈ place_subalgebra_1 (c : OnePoint K) (z a)) : exists_universal_support_polynomial c ^ (-a) • u ∈ CompatibleLieEmbedding c z :=
  tensor_span_mapping_criterion (exists_universal_support_polynomial c ^ (-a) • LinearMap.id) _ (fun _ hr _ hx => scaled_tensor_mem_lie_embedding a hr hx) hu
theorem support_polynomial_pow_bound {V : Type} [AddCommGroup V] [Module K V] [Module (RatFunc K) V]
    [IsScalarTower K (RatFunc K) V] (f : RatFunc K ⊗[K] W →ₗ[RatFunc K] V) (N : Submodule K V)
    (h : ∀ a, ∀ r ∈ Pol_101 (c : OnePoint K), ∀ x ∈ z a, exists_universal_support_polynomial c ^ (-a) • f (r ⊗ₜ x) ∈ N) {w} (hw : w ∈ CompatibleLieEmbedding c z) :
    f w ∈ N := by
  have : CompatibleLieEmbedding c z ≤ N.comap (f.restrictScalars K) := Submodule.span_le.2 <| by
    rintro _ ⟨a, r, hr, x, hx, rfl⟩
    simpa using h a r hr x hx
  exact this hw
theorem base_change_mem_compatible_lattice (f : Module.End K W) (hf : ∀ a, ∀ x ∈ z a, f x ∈ z' a) {w} (hw : w ∈ CompatibleLieEmbedding c z) :
    f.baseChange (RatFunc K) w ∈ CompatibleLieEmbedding c z' :=
  support_polynomial_pow_bound _ _ (fun a _ hr x hx => scaled_tensor_mem_lie_embedding a hr (hf a x hx)) hw
theorem exists_power_smul_mem_place_subalgebra {R : ℕ} (hz : ∀ a : ℤ, (R : ℤ) < a → z a = ⊥) {w} (hw : w ∈ CompatibleLieEmbedding c z) :
    exists_universal_support_polynomial c ^ R • w ∈ place_subalgebra_1 (c : OnePoint K) (⊤ : Submodule K W) := by
  refine support_polynomial_pow_bound (exists_universal_support_polynomial c ^ R • LinearMap.id) _ (fun a r hr x hx => ?_) hw
  rcases lt_or_ge (R : ℤ) a with ha | ha
  · obtain rfl : x = 0 := by simpa [hz a ha] using hx
    simp
  · rw [LinearMap.smul_apply, smul_smul, ← zpow_natCast, ← zpow_add₀ (universal_support_ne_zero c)]
    exact place_subalgebra_closed_under_scaling (linear_factor_zpow_mem c (by omega)) (tensor_mem_place_subalgebra hr trivial)
theorem scaled_coordinate_regular (anti : Antitone z) {a : ℤ} {φ : Module.Dual K W} (hφ : ∀ x ∈ z a, φ x = 0) {w}
    (hw : w ∈ CompatibleLieEmbedding c z) : exists_universal_support_polynomial c ^ (a - 1) * co φ w ∈ Pol_101 (c : OnePoint K) := by
  refine support_polynomial_pow_bound (exists_universal_support_polynomial c ^ (a - 1) • co φ) (Subalgebra.toSubmodule (Pol_101 c)) (fun a' r hr x hx => ?_) hw
  rw [LinearMap.smul_apply, smul_smul, ← zpow_add₀ (universal_support_ne_zero c), dual_evaluation_pure_tensor]
  rcases le_or_gt a a' with ha | ha
  · simp [hφ x (anti ha hx)]
  · exact (Pol_101 _).mul_mem (linear_factor_zpow_mem c (by omega)) ((Pol_101 _).smul_mem hr _)
end CompatibleLieEmbedding

structure FilteredRationalSection {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) (w : RatFunc K ⊗[K] W) : Prop where
  node : ∀ v, w ∈ CompatibleLieEmbedding (b v) (z v)
  off : ∀ s : K, (∀ v, s ≠ b v) → w ∈ place_subalgebra_1 (s : OnePoint K) (⊤ : Submodule K W)
  infty : (RatFunc.X : RatFunc K) ^ c • w ∈ place_subalgebra_1 OnePoint.infty (⊤ : Submodule K W)

namespace FilteredRationalSection
variable {k : ℕ} {b : Fin k → K} {z : Fin k → ℤ → Submodule K W} {c c' : ℤ} {w : RatFunc K ⊗[K] W}
theorem dist_le_of_approximates_linear (h : FilteredRationalSection b z c w) (hc : c' ≤ c) : FilteredRationalSection b z c' w := by
  refine ⟨h.node, h.off, ?_⟩
  have := place_subalgebra_closed_under_scaling (nonpositive_power_mem_at_infinity (sub_nonpos.2 hc)) h.infty
  rwa [smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel] at this
theorem stable_under_base_changed_endomorphism (h : FilteredRationalSection b z c w) (f : Module.End K W) (hf : ∀ v a, ∀ x ∈ z v a, f x ∈ z v a) :
    FilteredRationalSection b z c (f.baseChange (RatFunc K) w) := by
  refine ⟨fun v => base_change_mem_compatible_lattice f (hf v) (h.node v),
    fun s hs => base_change_mem_place_subalgebra (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) (h.off s hs), ?_⟩
  rw [← map_smul]
  exact base_change_mem_place_subalgebra (S := ⊤) (S' := ⊤) f (fun _ _ => trivial) h.infty
end FilteredRationalSection
def gen {k : ℕ} (b : Fin k → K) (z : Fin k → ℤ → Submodule K W) (c : ℤ) :
    Submodule (RatFunc K) (RatFunc K ⊗[K] W) := Submodule.span (RatFunc K) {w | FilteredRationalSection b z c w}

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_6
