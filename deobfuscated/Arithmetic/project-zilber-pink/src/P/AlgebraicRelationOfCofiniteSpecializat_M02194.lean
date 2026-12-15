module

public import P.Core_M98568

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

export Ari_102.PrimeLocalAnalysis (characteristic_locus IntegralFieldRealization Loc thi_100 siegel_uniformization_1 Indep prime_power_lift_condition_reindex)
abbrev configuration_permutation_subgroup := Ari_102.configuration_permutation_subgroup prime_measure_index
noncomputable def valuation_bound_weighted_family {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def exists_threshold_for_log_bound (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure UltrafilterScale where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  blo_104 : Tendsto J atTop atTop
  n : ℕ

noncomputable def UltrafilterScale.P₀ (R : UltrafilterScale) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def UltrafilterScale.ultrafilter_scale_value (R : UltrafilterScale) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev prime_residue_family := ℕ → characteristic_locus → ℤ
abbrev ProjectiveVarieties_1 := ℕ → configuration_permutation_subgroup
abbrev prime_measure_index_1 := ℕ → ℤ

@[simp] theorem smul_residue_family_apply (u : prime_measure_index_1) (Z : prime_residue_family) (i : ℕ) (ω : characteristic_locus) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction ProjectiveVarieties_1 prime_residue_family where
  smul g Z i := prime_power_lift_condition_reindex (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev algebraic_relation_of_cofinite_specializations (u : ℕ → ℕ) : prime_measure_index_1 := fun i => (u i : ℤ)
instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace UltrafilterScale
variable (R : UltrafilterScale)

noncomputable def uniform_bound_of_projective_generators (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def admissible_error_sequence (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def residue_family_compatible (Z Z' : prime_residue_family) : Prop := R.admissible_error_sequence fun i => IntegralFieldRealization.real {ω | Z i ω ≠ Z' i ω}
def residue_families_compatible {σ : Type} [Fintype σ] (Z Z' : σ → prime_residue_family) : Prop :=
  R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α i ω) (IntegralFieldRealization.map fun ω α => Z' α i ω)
noncomputable def hom_100 (z : ℕ → ℝ) : ℝ := R.uniform_bound_of_projective_generators fun i => z i / R.J i
def max_valuation_eq_pow_mul_max_valuation (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.ultrafilter_scale_value i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def prime_residue_bounds {σ : Type} [Fintype σ] (Z : σ → prime_residue_family) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.max_valuation_eq_pow_mul_max_valuation (z α)) ∧
    R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α i ω) (Measure.pi fun α => exists_threshold_for_log_bound (z α i))
def locus_weight_bound (Z : prime_residue_family) (z : ℕ → ℝ) : Prop := R.prime_residue_bounds (fun _ : Unit => Z) fun _ => z
def residue_family_compatible_1 {σ : Type} [Fintype σ] (Z : σ → prime_residue_family) (Q : σ → ℕ → ℕ) : Prop :=
  R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def finite_family_count_condition (u : prime_measure_index_1) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def rooted_direction_relation (Y : prime_residue_family) (N : ℕ → ℝ) : Prop := R.admissible_error_sequence fun i => IntegralFieldRealization.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def exists_group_factorization (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def equivariant_prime_family_bound (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.exists_group_factorization i).card
theorem prime_family_univ_tendsto_zero : Tendsto (R.equivariant_prime_family_bound Set.univ) (R.U : Filter ℕ) (𝓝 0) := by
  have h0 : R.equivariant_prime_family_bound Set.univ = fun _ => 0 := by
    funext i
    simp [equivariant_prime_family_bound]
  rw [h0]
  exact tendsto_const_nhds
theorem prime_family_superset_tendsto_zero {A B : Set (ℕ × ℕ)} (h : Tendsto (R.equivariant_prime_family_bound A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.equivariant_prime_family_bound B) (R.U : Filter ℕ) (𝓝 0) := by
  have hle : ∀ i, R.equivariant_prime_family_bound B i ≤ R.equivariant_prime_family_bound A i := by
    intro i
    have hfin : ({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A} : Set ℕ).Finite :=
      (R.exists_group_factorization i).finite_toSet.subset fun P hP => hP.1
    have hsub : ({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ B} : Set ℕ) ⊆ {P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A} :=
      fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩
    unfold equivariant_prime_family_bound
    gcongr
  exact squeeze_zero (fun i => by unfold equivariant_prime_family_bound; positivity) hle h
theorem prime_family_inter_tendsto_zero {A B : Set (ℕ × ℕ)} (h : Tendsto (R.equivariant_prime_family_bound A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.equivariant_prime_family_bound B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.equivariant_prime_family_bound (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  have hsum : Tendsto (fun i => R.equivariant_prime_family_bound A i + R.equivariant_prime_family_bound B i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using h.add h'
  apply squeeze_zero (fun i => by unfold equivariant_prime_family_bound; positivity) _ hsum
  intro i
  have hunion : ({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A ∩ B} : Set ℕ) ⊆
      {P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ B} := by
    rintro P ⟨hw, hAB⟩
    by_cases hA : (i, P) ∈ A
    · exact Or.inr ⟨hw, fun hB => hAB ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hw, hA⟩
  have hfin : ({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ B} : Set ℕ).Finite :=
    (R.exists_group_factorization i).finite_toSet.subset fun P hP => hP.elim (fun h => h.1) (fun h => h.1)
  have hcard : (({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A ∩ B} : Set ℕ).ncard : ℝ) ≤
      ({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ A} : Set ℕ).ncard + ({P | P ∈ R.exists_group_factorization i ∧ (i, P) ∉ B} : Set ℕ).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hunion hfin).trans (Set.ncard_union_le _ _)
  unfold equivariant_prime_family_bound
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
def field_condition_of_adjoint_spectrum : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.equivariant_prime_family_bound A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.prime_family_univ_tendsto_zero
  sets_of_superset := R.prime_family_superset_tendsto_zero
  inter_sets := R.prime_family_inter_tendsto_zero
def prime_scale_filter : Filter (ℕ × Nat.Primes) := R.field_condition_of_adjoint_spectrum.comap fun p => (p.1, p.2.1)
def prime_residue_family_condition {σ : Type} [Fintype σ] (Z : σ → prime_residue_family) : Prop :=
  (fun p : ℕ × ℕ => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.field_condition_of_adjoint_spectrum]
    fun p => 1 / R.J p.1

def joint_vs_product_residue_error {τ : Type} [Fintype τ] (Z : prime_residue_family) (V : τ → prime_residue_family) : Prop :=
  R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, fun β => V β i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map fun ω β => V β i ω))
def SubmodulePreorder (Q : ℕ → ℕ) (Z Z' : prime_residue_family) : Prop := R.admissible_error_sequence fun i => IntegralFieldRealization.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def PeriodIsogenyData {σ : Type} [Fintype σ] (Z : σ → prime_residue_family) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations (Q α))) →
    (∀ α, Q α = 1 ∨ R.hom_100 (fun i => Real.log (Q α i)) < t α) → R.residue_family_compatible_1 Z Q
def prime_power_residue_family_condition {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → prime_residue_family)
    (E : ∀ p : ℕ × Nat.Primes, σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => thi_100 fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.prime_scale_filter]
      fun p => 1 / R.J p.1

def projective_family_condition {ι : Type} (H : ι → Set ProjectiveVarieties_1) : Prop :=
  ∃ (g : ProjectiveVarieties_1) (I : ι → ℕ → Finset prime_measure_index), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : configuration_permutation_subgroup).1 ω m = ω m}
end UltrafilterScale

end Ari_102.number_field_zeta_condition
