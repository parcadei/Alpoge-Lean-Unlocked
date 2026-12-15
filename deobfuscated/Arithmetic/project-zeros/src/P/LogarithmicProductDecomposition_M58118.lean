module

public import P.TendstoOfFlatValuationTransfer_M59340

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteBlockFamilies
open Flat (half_support_integral)

variable (F : Flat) {q : ℕ}

abbrev LogarithmicProductDecomposition (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_product_eq_sum_log {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (LogarithmicProductDecomposition n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  exact Real.log_prod fun r _ => by exact_mod_cast (hn r).ne'

open Classical in
def block_valuation_transfer (n : Fin q → ℕ) (p₀ : double_block_equiv) (p : Fin q → double_block_equiv) (c : ℝ) : Moc_101 (LogarithmicProductDecomposition n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  sum_index_eq := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  wei_121 := c

variable {n : Fin q → ℕ}

def block_family_section (p₀ : double_block_equiv) (p : Fin q → double_block_equiv) (c : ℝ) (ω : LogarithmicProductDecomposition n) : ∀ l, (block_valuation_transfer n p₀ p c).X l :=
  Option.rec ω ω

theorem block_transfer_compatible (p₀ : double_block_equiv) (p : Fin q → double_block_equiv) (c : ℝ) : local_transfer_compatible (block_valuation_transfer n p₀ p c) (block_family_section p₀ p c) := by
  refine local_transfer_of_unique_support (fun ω => by simp [block_valuation_transfer, block_family_section]) fun ω z h => ?_
  simp only [block_valuation_transfer] at h
  split_ifs at h with hz
  · funext o
    cases o with
    | none => exact hz.1
    | some i => exact hz.2 i
  · exact absurd rfl h

theorem evaluation_eq_constant (p₀ : double_block_equiv) (p : Fin q → double_block_equiv) (c : ℝ) (x) : (block_valuation_transfer n p₀ p c).norm_sum_le_homogeneous_card x = c := by
  simp [Moc_101.norm_sum_le_homogeneous_card, block_valuation_transfer]

private theorem mutual_block_sum_compatibility {S : Type} [Fintype S] {μ : S → ℚ} {a b : FiniteVariableFamily} {φ : S → ∀ v, a.X v}
    {ψ : S → ∀ v, b.X v} (ha : weighted_joint_law a μ φ) (hb : weighted_joint_law b μ ψ)
    (hab : ∀ v, block_sum_compatible b ψ (a.y v) fun s => φ s v) (hba : ∀ v, block_sum_compatible a φ (b.y v) fun s => ψ s v)
    (hw : ∀ s, a.norm_sum_le_homogeneous_card (φ s) = b.norm_sum_le_homogeneous_card (ψ s)) {G : ℝ} (hG : 0 < G) : a.ex F G = b.ex F G :=
  le_antisymm (by simpa using ha.ex_le_exp_mul hb hab (c := 0) (fun s => by simp [hw]) F hG)
    (by simpa using hb.ex_le_exp_mul ha hba (c := 0) (fun s => by simp [hw]) F hG)

private theorem norm_sum_eq_zero_of_weights_zero {a : FiniteVariableFamily} (hw : ∀ v x, a.wt v x = 0) (h0 : a.wei_121 = 0) (x) : a.norm_sum_le_homogeneous_card x = 0 := by
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, hw, h0]

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def valuation_comparison_of_transcendental (n : Fin q → ℕ) (y : Fin q → U → double_block_equiv) : FiniteVariableFamily where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : LogarithmicProductDecomposition n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  wei_121 := 0

theorem weighted_joint_law_product (y : Fin q → U → double_block_equiv) :
    weighted_joint_law (valuation_comparison_of_transcendental n y) (fun _ : LogarithmicProductDecomposition n => 1) fun ω (v : Fin q × U) => ω v.1 :=
  fun _ => rfl

theorem valuation_norm_sum_eq_zero (y : Fin q → U → double_block_equiv) (x) : (valuation_comparison_of_transcendental n y).norm_sum_le_homogeneous_card x = 0 := by
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, valuation_comparison_of_transcendental]

theorem pair_exponential_eq [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → double_block_equiv) (G : ℝ) :
    (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).ex F G = Real.exp (half_support_integral y * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hT : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).T ≠ 0 := fun h => by
    have := congrFun h fun _ => m
    simp [FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover] at this
    exact one_ne_zero this
  rw [FiniteVariableFamily.ex_eq_exp_of_ne_zero F G hT, FiniteVariableFamily.support_integral_log_card]

theorem empty_product_exponent (n : Fin 0 → ℕ) (y : Fin 0 → U → double_block_equiv) {G : ℝ} (hG : 0 < G) :
    (valuation_comparison_of_transcendental n y).ex F G = 1 := by
  have hb := (constant_weight_placement Unit fun _ : Unit => (0 : double_block_equiv)).exists_integral_reindexing (Equiv.ofUnique (LogarithmicProductDecomposition n) Unit)
  rw [mutual_block_sum_compatibility F (weighted_joint_law_product y) hb (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ => (norm_sum_eq_zero_of_weights_zero (fun _ _ => rfl) rfl _).trans (norm_sum_eq_zero_of_weights_zero (fun _ _ => rfl) rfl _).symm) hG,
    pair_exponential_eq]
  simp

theorem product_exponent_cons [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → double_block_equiv) {G : ℝ}
    (hG : 0 < G) : (valuation_comparison_of_transcendental n y).ex F G =
      (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (Fin (n 0)) (y 0)).ex F G * (valuation_comparison_of_transcendental (Fin.tail n) (Fin.tail y)).ex F G := by
  have hb := (constant_weight_placement (Fin (n 0)) (y 0)).mul (weighted_joint_law_product (n := Fin.tail n) (Fin.tail y))
  simp only [mul_one] at hb
  have ha := (weighted_joint_law_product (n := n) y).exists_integral_reindexing (Fin.consEquiv fun r => Fin (n r))
  rw [← FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero, mutual_block_sum_compatibility F ha hb ?_ ?_ (fun _ => (norm_sum_eq_zero_of_weights_zero (fun _ _ => rfl) rfl _).trans
    (norm_sum_eq_zero_of_weights_zero (by rintro (v | v) x <;> rfl) (by simp [FiniteVariableFamily.mul, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, valuation_comparison_of_transcendental]) _).symm) hG]
  · rintro ⟨r, u⟩
    cases r using Fin.cases with
    | zero => exact fun s s' hs => hs (.inl u) rfl
    | succ r => exact fun s s' hs => hs (.inr (r, u)) rfl
  · rintro (u | ⟨r, u⟩) s s' hs
    · exact hs (0, u) rfl
    · exact hs (r.succ, u) rfl

theorem product_exponent_eq_exp [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → double_block_equiv) {G : ℝ} (hG : 0 < G) :
    (valuation_comparison_of_transcendental n y).ex F G = Real.exp ((∑ r, half_support_integral (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [empty_product_exponent F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [product_exponent_cons F n y hG, pair_exponential_eq, ih (n := Fin.tail n) (fun r => hn r.succ),
      Fin.sum_univ_succ, add_div, Real.exp_add, Fintype.card_fin]
    rfl
end units

theorem exponential_product_formula (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : double_block_equiv) (p p' : Fin q → double_block_equiv) (c c' : ℝ)
    {G : ℝ} (hG : 0 < G) :
    (exi_114 s (block_valuation_transfer n p₀' p' c') (block_valuation_transfer n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (half_support_integral ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  have ha := weighted_joint_law_identity s (block_transfer_compatible (n := n) p₀' p' c') (block_transfer_compatible p₀ p c)
  have hb := (weighted_joint_law_product (n := n) fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]).up
    (c' + c - s * Real.log (Fintype.card (LogarithmicProductDecomposition n)))
  rw [mutual_block_sum_compatibility F ha hb ?_ ?_ ?_ hG, FiniteVariableFamily.ex_up_eq_int_cast, product_exponent_eq_exp F hn _ hG, log_card_product_eq_sum_log hn,
    ← Real.exp_add, ← add_div]
  · congr 2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    · exact funext fun r => hs (r, 2) rfl
    · exact hs (r, 3) rfl
    · exact funext fun r => hs (r, 0) rfl
    · exact hs (r, 1) rfl
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    · exact congrFun (hs (.inr none) rfl) r
    · exact hs (.inr (some r)) rfl
    · exact congrFun (hs (.inl none) rfl) r
    · exact hs (.inl (some r)) rfl
  · intro ω
    rw [joint_entropy_lower_bound, evaluation_eq_constant, evaluation_eq_constant]
    simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.up, valuation_comparison_of_transcendental]

theorem convex_interpolation_estimate {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : double_block_equiv) (p p' : ι → Fin q → double_block_equiv) (c c' : ι → ℝ) (t t' : κ → Fin q → double_block_equiv) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => block_valuation_transfer n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ (t k) (d k)) (fun i => block_valuation_transfer n p₀ (p i) (c i)) m).ex F G
          ^ (1 - θ) *
        (homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ (t' k) (d' k)) (fun i => block_valuation_transfer n p₀ (p' i) (c' i)) m).ex F G
          ^ θ := by
  let P := homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ (t k) (d k)) (fun i => block_valuation_transfer n p₀ (p i) (c i)) m
  let P' := homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ (t' k) (d' k)) (fun i => block_valuation_transfer n p₀ (p' i) (c' i)) m
  convert FiniteVariableFamily.reweighted_expectation_convex F P P.y P'.y P.wt P'.wt P.wei_121 P'.wei_121 hθ hG using 3
  · simp only [P, P', homogeneous_zero_of_linear_tests, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, FiniteVariableFamily.reweight_variable_family]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Moc_101.eval_sum_elim_eq_algebra_map_mul, block_valuation_transfer, Option.elim_none, Option.elim_some,
          Pi.add_apply, Pi.smul_apply] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by ring : (0 : ℝ) = (1 - θ) * 0 + θ * 0)
    · simp [Moc_101.eval_sum_elim_eq_algebra_map_mul]
      ring
  · rfl
  · rfl

end Ari_102.FiniteConfigurations.FiniteBlockFamilies
