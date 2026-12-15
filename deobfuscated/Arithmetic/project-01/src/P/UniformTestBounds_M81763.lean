module

public import P.ExistsResidueFamilyRefinement_M26283
public import P.ExistsIntegralAdjointSeparator_M19805
import P.ExistsSiegelCombinationMatrix_M13140

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.ModularMeasure_4
open PrimeWeightedMeasure
variable {R : UltrafilterScale} {σ : Type} [Fintype σ]

def large_degree_power_bounds (R : UltrafilterScale) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem tower_constants_coordinate (z : σ → ℕ → ℝ) (α : σ) : EquivariantCone.Tow_100 R (large_degree_power_bounds R z) (z α) := fun k => ⟨(α, k), rfl⟩

def UniformTestBounds (W : EquivariantCone R) (Z : σ → prime_residue_family) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → prime_residue_family), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) → W.Num_100 (large_degree_power_bounds R z) P →
    R.prime_residue_bounds Z₂ z → (∀ α, R.SubmodulePreorder (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem coprime_log_growth_estimate {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.hom_100 (z α)) :
    ∃ H : Fin m → Set ProjectiveVarieties_1, UltrafilterScale.projective_family_condition H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.SubmodulePreorder (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have comparison_value := fun α => tendsto_log_product_pow_div Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at comparison_value
  refine coprime_family_reduction h.1 (fun b α i => u b i ^ k α) ?_
    (h.bounded_doubled_coordinates (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => count_condition_of_tendsto (comparison_value α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => eventually_two_le_of_log_limit hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((UltrafilterScale.padic_limit_eq_of_congruent (comparison_value α)).trans_lt (ht α))

theorem cone_condition_of_prime_windows (W : EquivariantCone R) {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : UniformTestBounds W Z z k a e) {Ps : ℕ → Finset ℕ} (h_mem_156 : ∀ i, Ps i ⊆ R.exists_group_factorization i)
    (hlo_168 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Num_100 (large_degree_power_bounds R z) P)
    (ok : (PadicComplexValuation.fin fun i => ∏ P ∈ Ps i, P).AffineRelationSystem R) (G : Subgroup ProjectiveVarieties_1)
    (hG : ∀ g ∈ G, ∀ α, R.SubmodulePreorder (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjectiveVarieties_1)⟩
  obtain ⟨p, fix, mab_100⟩ := Had_100.exists_invariant_representative (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.map_smul_1 _ _ _ ok, W.smul_kernel_eq _ _ _ fun α => ⟨_, h.specialization_add_smul α⟩, dist_comm]
      refine W.valuation_dist_of_prime_selection Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (h_mem_156 i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => h_mem_156 i hi) (hlo_168 P hP) (h.smul g) fun α => ?_
      exact submodule_preorder_of_eventually_dvd (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, mab_100⟩

theorem approximate_translation_weight_bound {a' b c : ℕ → ℕ} (W : ValuedEquivariantCone R a' b c) {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : UniformTestBounds W.toEquivariantCone Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.hom_100 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (PadicComplexValuation.fin (u β)).AffineRelationSystem R ∧ (PadicComplexValuation.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties_1, UltrafilterScale.projective_family_condition H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, h_mem_156, h_loc_22551, hlo_168⟩ := W.good (large_degree_power_bounds R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, h_loc_16958⟩ :=
    R.exists_finite_index_families 𝒢 h_mem_156 h_loc_22551 1 (UltrafilterScale.finite_family_count_const 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_mem_156 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, h_loc_24305⟩ := coprime_log_growth_estimate h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw h_loc_16958 hcop hk ht
  have point := fun β => (hH.exists_subgroup_of_finite_family β).elim fun G hG => (cone_condition_of_prime_windows W.toEquivariantCone h st
    (fun i => (hPs β i).trans (h_mem_156 i)) (fun P hP => hlo_168 P (hP.mono fun i hi => hPs β i hi))
    (affine_system_of_log_limit hw (h_loc_16958 β)) G fun g hg α => h_loc_24305 β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix mab_100 using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨affine_system_of_log_limit hw (h_loc_16958 β), UltrafilterScale.padic_limit_eq_of_congruent (h_loc_16958 β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, mab_100⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)

end Ari_102.number_field_zeta_condition.ModularMeasure_4
