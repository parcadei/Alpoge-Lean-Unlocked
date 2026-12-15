import P.ReductionOfCanonicalHeightHypotheses_M55608

noncomputable section
namespace w_arith.SmoothCurve_1
open Module NumberField

structure MarkedFamilyRationalFunctions : Type 1 extends EtaleMarkedSchemeFamily where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  relative_function_field_iff_valuation_patch_cover : relative_function_field_condition π toEtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord
  pos : 0 < k
  presentation : BoundedIntegralFrame toEtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord s r k

def MonotoneChainCompleteness : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → MarkedFamilyRationalFunctions), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.prime_matrix_condition_of_siegel_geometry = g → P.residue_degree_eq_finrank_of_surjective = m → ∃ i w, (Φ i).pair_weight_condition (Φ i).s (Φ i).r (Φ i).k m P w

def mordell_parameter_condition (γ n : ℕ) (h : mordell_parameter_space) : Prop := ∀ Φ : MarkedFamilyRationalFunctions, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.prime_matrix_condition_of_siegel_geometry = γ → Φ.pair_weight_condition Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c

def monotone_chain_mordell_height_condition : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, mordell_parameter_condition γ n h ∧ ∀ h', mordell_parameter_condition γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.prime_matrix_condition_of_siegel_geometry = γ → P.residue_degree_eq_finrank_of_surjective = n - 1 → |h' F P - h F P| ≤ c

def mordell_point_bound_condition : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, mordell_parameter_condition γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.prime_matrix_condition_of_siegel_geometry = γ → P.residue_degree_eq_finrank_of_surjective = n - 1 →
    h F P ≤ (1 + ε) * P.conductor_1 + C

def sharp_mordell_height_condition : Prop := ∀ (Φ Φ' : MarkedFamilyRationalFunctions) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.prime_matrix_condition_of_siegel_geometry = g → Φ.pair_weight_condition Φ.s Φ.r Φ.k m P w →
    Φ'.pair_weight_condition Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c

def chain_growth_condition (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, mordell_parameter_condition γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.prime_matrix_condition_of_siegel_geometry = γ →
    P.residue_degree_eq_finrank_of_surjective = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor_1 + G s + c

def mordell_uniformity_condition : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, sharp_mordell_condition_at_parameter γ n h → mordell_parameter_condition γ n h

end w_arith.SmoothCurve_1
