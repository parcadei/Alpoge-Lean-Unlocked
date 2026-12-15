module
public import P.ThreeSets_M90735
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open Finset Real NumberField IsDedekindDomain Module w_arith.V.EffectiveForm_1 Height AbcStatement_1
open scoped Pointwise Classical

def dedekind_reduction_condition_4 : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s → real_parameter_pair_condition ε (1 / 2 ^ (50 * s))

def approximation_constant_condition (ε κ₁ K₁ : ℝ) : Prop := ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.adic_lifting_property → μ₂.adic_lifting_property →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.analytic_component_size (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.analytic_component_size fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.analytic_component_size (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.analytic_component_size fun ω => mu ω = l) →
  (μ₁.witt_filtration_finset_prod μ₂).observable_dependence W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.joint_information (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.joint_information (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.joint_information (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.joint_information (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.witt_filtration_finset_prod μ₂).nonempty_limit_model_reindex W).analytic_component_size (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.adic_integral (fun ω => |(X ω : ℝ)|) + μ₂.adic_integral (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def IntegralZeroSetBounds : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s →
  approximation_constant_condition ε (1 / 2 ^ (16000 * s ^ 2)) (2 ^ (16000 * s ^ 2))

def ScaleHierarchy : Prop := ∀ (s : ℕ) (η : ℝ), η ≤ 1 → 1 ≤ η * s → ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).joint_information (fun ω => Quotient.mk (embedding_norm_bound_of_galois_bounds K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def dedekind_field_estimate_5 : Prop := ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ₁ → 0 < K₁ → approximation_constant_condition ε κ₁ K₁ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RationalShadowApproximation K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → σ.approximation_threshold P A B C ε κ R₀ →
    ∀ q ∈ σ.exceptional_prime_set P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.prime_approximation_condition_1 B C q Δ m K₁ κ₁

def dedekind_bound_condition_8 : Prop := ∀ (t : ℕ) (ε κ : ℝ), 1 ≤ ε * t → 1 ≤ κ * t → real_parameter_pair_condition ε κ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RationalShadowApproximation K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ C → σ.approximation_threshold P A B C ε κ R₀ → ∀ q ∈ σ.exceptional_prime_set P C, ∀ (Δ : ℕ) (m : K → ℤ),
      σ.prime_approximation_condition_1 B C q Δ m t (1 / t) → 1 / 2 ^ 2 ^ (200 * t ^ 3) ≤ σ.prime_weight_error B C q Δ R₀

def absolute_value_extension_property : Prop := ∀ n u R₀ : ℕ, tower_1 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u → 1 ≤ R₀ →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
    2 ^ (u + 2) ^ 3 * (10 * R₀) ^ (10 * (n + 1)) ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) →
    (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) → uniform_ideal_estimate K (1 / u) u R₀

def number_field_absolute_value_laws : Prop := dedekind_reduction_condition_4 → IntegralZeroSetBounds → ScaleHierarchy → dedekind_field_estimate_5 → dedekind_bound_condition_8 → absolute_value_extension_property

def nat_function_growth_condition : Prop := ∀ (r H : ℕ) (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeight_1 x ≤ H) → #U ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1))

def effective_dedekind_condition : Prop := ∀ (e m : ℕ) (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) → (#((Fintype.piFinset U).filter fun u => Exceptional_1 e u) : ℝ) * R ≤
    (2 ^ (e + 2) ^ (m + 2) : ℕ) * #(Fintype.piFinset U)

def dedekind_integral_model_condition : Prop := ∀ (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeight_1 (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * r ^ 2)

def ScaleSeparationBounds (G : ℕ → ℕ) : Prop := ∀ (r k g : ℕ) (ε : ℝ), 3 * k + 2 ≤ g → r ≤ g → 3 ≤ ε * g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, valuation_pow_degree_le_of_total_degree_le q s = 0 ∧ ∀ j, valuation_pow_degree_le_of_total_degree_le q (u j) = 0) → affineHeight_1 s ≤ T → (∀ j, affineHeight_1 (u j) ≤ T) →
    ¬ Exceptional_1 (G g) (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (valuation_pow_degree_le_of_total_degree_le q (u j - 1)) : ℝ) * log_residue_norm q) / finrank ℚ K ≤
        ∑ q ∈ S, log_residue_norm q + (4 * r ^ 2 + 1) * T + ε * ∑ j, affineHeight_1 (u j) + (2 * r ^ 2 + 2 * k + G g)

def dedekind_prime_condition_26 : Prop := dedekind_integral_model_condition → ∀ G : ℕ → ℕ, dedekind_growth_condition G → ScaleSeparationBounds G

def dedekind_growth_bound_1 (G : ℕ → ℕ) : Prop := ∀ u g : ℕ, 1 ≤ u → g = 2000 * u ^ 5 → g ≤ G g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ¬ uniform_ideal_estimate K (1 / u) u (2 ^ (G g + 2) ^ g)

def dedekind_field_condition_76 : Prop := nat_function_growth_condition → effective_dedekind_condition → ∀ G, ScaleSeparationBounds G → dedekind_growth_bound_1 G

def pair_of_inter_by_repetition : Prop := ∀ N₀ : ℕ → ℕ → ℕ, (∀ d n, 1 ≤ N₀ d n) → SumProductWith_1 N₀ →
  ManyFoldWith_1 fun h d n => (2 * N₀ d (h ^ 2 * (n + 1) - 1)) ^ h

def PrimeFamilyCompatibility : Prop := (∀ j x y, x ≤ y → tower_1 j x ≤ tower_1 j y) ∧ (∀ j x, x ≤ tower_1 j x) ∧
  (∀ d n u g : ℕ, u = tower_1 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) → g = 2000 * u ^ 5 →
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (tower_1 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      tower_1 9 (10 ^ 9 * (n + 1) ^ 2 + d)) ∧
  ∀ h d n : ℕ, 2 ≤ h → (2 * tower_1 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
    tower_1 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

theorem arithmetic_growth_of_auxiliary_bounds (left : absolute_value_extension_property) (prime_family_compatible_of_local : PrimeFamilyCompatibility) (telescope : pair_of_inter_by_repetition)
    (none : dedekind_growth_bound_1 fun g => tower_1 5 (10 ^ 8 * (g + 1) ^ 3)) : ThreeSets_1 ∧ ManyTerms_1 := by
  obtain ⟨mono, self, three, many⟩ := prime_family_compatible_of_local
  have sp : ThreeSets_1 := by
    intro d n F _ _ hF A B C N hA hB hC h_lt_478 h_loc_13934 hAN hBN h_le_1955 hN
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ : ∃ u, u = tower_1 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = 2000 * u ^ 5 := ⟨_, rfl⟩
    have hd : 3 * 10 ^ 8 * (n + 1) ^ 2 + d ≤ u := hu ▸ self _ _
    have hn : 0 < (n + 1) ^ 2 := by positivity
    have hG : g ≤ tower_1 5 (10 ^ 8 * (g + 1) ^ 3) :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 1); omega) (self _ _)
    have hu' : tower_1 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u := (mono 3 _ _ (Nat.le_add_right _ d)).trans hu.ge
    exact none u g (by omega) hg hG F (by omega)
      (left n u _ hu' Nat.one_le_two_pow F (by omega) A B C N hA hB hC h_lt_478 h_loc_13934
        hAN hBN h_le_1955 ((three d n u g hu hg).trans hN) h.1 h.2)
  refine ⟨sp, fun h d n hh F _ _ hF A hA => (telescope _ (fun d n => ?_) sp h d n hh F hF A hA).trans ?_⟩
  · have hn : 0 < (n + 1) ^ 2 := by positivity
    exact le_trans (by omega) (self 9 (10 ^ 9 * (n + 1) ^ 2 + d))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast many h d n hh) (le_max_of_le_left (Nat.cast_nonneg _))

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
