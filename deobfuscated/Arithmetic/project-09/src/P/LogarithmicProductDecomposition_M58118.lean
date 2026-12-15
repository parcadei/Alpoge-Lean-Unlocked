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
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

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

def block_family_section (p₀ : double_block_equiv) (p : Fin q → double_block_equiv) (c : ℝ) (ω : LogarithmicProductDecomposition n) : ∀ l, (block_valuation_transfer n p₀ p c).X l := Option.rec ω ω

theorem block_transfer_compatible (p₀ : double_block_equiv) (p : Fin q → double_block_equiv) (c : ℝ) : local_transfer_compatible (block_valuation_transfer n p₀ p c) (block_family_section p₀ p c) := by
  refine local_transfer_of_unique_support (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun eva_108 => hz (ite_eq_right eva_108)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem evaluation_eq_constant (p₀ : double_block_equiv) (p : Fin q → double_block_equiv) (c : ℝ) (x) : (block_valuation_transfer n p₀ p c).norm_sum_le_homogeneous_card x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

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
    weighted_joint_law (valuation_comparison_of_transcendental n y) (fun _ : LogarithmicProductDecomposition n => 1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem valuation_norm_sum_eq_zero (y : Fin q → U → double_block_equiv) (x) : (valuation_comparison_of_transcendental n y).norm_sum_le_homogeneous_card x = 0 := (add_zero _).trans sum_const_zero

theorem pair_exponential_eq [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → double_block_equiv) (G : ℝ) :
    (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).ex F G = Real.exp (half_support_integral y * Real.log (Fintype.card M) / G) := by
  have hT : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [FiniteVariableFamily.ex, ite_eq_right hT, FiniteVariableFamily.support_integral_log_card]

theorem empty_product_exponent (n : Fin 0 → ℕ) (y : Fin 0 → U → double_block_equiv) {G : ℝ} (hG : 0 < G) : (valuation_comparison_of_transcendental n y).ex F G = 1 := by
  have h := (constant_weight_placement Unit fun _ : Unit => (0 : double_block_equiv)).exists_integral_reindexing (Equiv.ofUnique (LogarithmicProductDecomposition n) Unit)
  have h_le_3987 : ∀ x, (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover Unit fun _ : Unit => (0 : double_block_equiv)).norm_sum_le_homogeneous_card x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (weighted_joint_law_product y).prime_degree_bounds_map_cast_int_matrix h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((valuation_norm_sum_eq_zero y _).trans (h_le_3987 _).symm).le
  have h2 := h.prime_degree_bounds_map_cast_int_matrix (weighted_joint_law_product y) (fun _ _ _ _ => rfl) fun _ => ((valuation_norm_sum_eq_zero y _).trans (h_le_3987 _).symm).ge
  rw [le_antisymm (h1.ex_le_exp_mul F hG) (h2.ex_le_exp_mul F hG), pair_exponential_eq]
  simp

theorem product_exponent_cons [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → double_block_equiv) {G : ℝ} (hG : 0 < G) :
    (valuation_comparison_of_transcendental n y).ex F G = (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (Fin (n 0)) (y 0)).ex F G * (valuation_comparison_of_transcendental (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((constant_weight_placement (Fin (n 0)) (y 0)).mul (weighted_joint_law_product (n := Fin.tail n) (Fin.tail y))).exists_integral_reindexing
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × LogarithmicProductDecomposition (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have h_le_3987 : ∀ x, ((FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (Fin (n 0)) (y 0)).mul (valuation_comparison_of_transcendental (Fin.tail n) (Fin.tail y))).norm_sum_le_homogeneous_card x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (weighted_joint_law_product y).prime_degree_bounds_map_cast_int_matrix h ?_ fun _ => ((valuation_norm_sum_eq_zero y _).trans (h_le_3987 _).symm).le
  have h2 := h.prime_degree_bounds_map_cast_int_matrix (weighted_joint_law_product y) ?_ fun _ => ((valuation_norm_sum_eq_zero y _).trans (h_le_3987 _).symm).ge
  · rw [le_antisymm (h1.ex_le_exp_mul F hG) (h2.ex_le_exp_mul F hG), FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem product_exponent_eq_exp [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → double_block_equiv) {G : ℝ} (hG : 0 < G) :
    (valuation_comparison_of_transcendental n y).ex F G = Real.exp ((∑ r, half_support_integral (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [empty_product_exponent F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [product_exponent_cons F n y hG, pair_exponential_eq, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem exponential_product_formula (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : double_block_equiv) (p p' : Fin q → double_block_equiv) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (exi_114 s (block_valuation_transfer n p₀' p' c') (block_valuation_transfer n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (half_support_integral ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → double_block_equiv := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := weighted_joint_law_identity s (block_transfer_compatible (n := n) p₀' p' c') (block_transfer_compatible p₀ p c)
  have hu := (weighted_joint_law_product (n := n) y).up (c' + c - s * Real.log (Fintype.card (LogarithmicProductDecomposition n)))
  have h_le_3987 : ∀ ω x, (exi_114 s (block_valuation_transfer n p₀' p' c') (block_valuation_transfer n p₀ p c)).norm_sum_le_homogeneous_card (paired_trace_assignment s (block_family_section p₀' p' c') (block_family_section p₀ p c) ω) =
      ((valuation_comparison_of_transcendental n y).up (c' + c - s * Real.log (Fintype.card (LogarithmicProductDecomposition n)))).norm_sum_le_homogeneous_card x := fun ω x => by
    rw [joint_entropy_lower_bound, evaluation_eq_constant, evaluation_eq_constant]
    exact (((up_apply _ _ x).trans (congrArg (· + _) (valuation_norm_sum_eq_zero y x))).trans (zero_add _)).symm
  have h1 := hp.prime_degree_bounds_map_cast_int_matrix hu ?_ fun _ => (h_le_3987 _ _).le
  have h2 := hu.prime_degree_bounds_map_cast_int_matrix hp ?_ fun _ => (h_le_3987 _ _).ge
  · rw [le_antisymm (h1.ex_le_exp_mul F hG) (h2.ex_le_exp_mul F hG), FiniteVariableFamily.ex_up_eq_int_cast, product_exponent_eq_exp F hn y hG, ← Real.exp_add, ← add_div,
      log_card_product_eq_sum_log hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem convex_interpolation_estimate {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : double_block_equiv)
    (p p' : ι → Fin q → double_block_equiv) (c c' : ι → ℝ) (t t' : κ → Fin q → double_block_equiv) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => block_valuation_transfer n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ (t k) (d k)) (fun i => block_valuation_transfer n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ (t' k) (d' k)) (fun i => block_valuation_transfer n p₀ (p' i) (c' i)) m).ex F G ^ θ := by
  let P := homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ (t k) (d k)) (fun i => block_valuation_transfer n p₀ (p i) (c i)) m
  let P' := homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ (t' k) (d' k)) (fun i => block_valuation_transfer n p₀ (p' i) (c' i)) m
  let h_loc_3166 := homogeneous_zero_of_linear_tests s (fun k => block_valuation_transfer n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => block_valuation_transfer n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → double_block_equiv := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have h_loc_6512 : ∀ x : double_block_equiv, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : h_loc_3166.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact h_loc_6512 _
    · exact h_loc_6512 _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact h_loc_6512 _
    · exact h_loc_6512 _
    · rfl
  have house_zero_2 : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : h_loc_3166.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, house_zero_2 x, rfl, house_zero_2 x]
  have h0 : h_loc_3166.wei_121 = (1 - θ) * P.wei_121 + θ * P.wei_121 := by
    change P.wei_121 = _
    ring
  have h := FiniteVariableFamily.reweighted_expectation_convex F P P.y y' P.wt w' P.wei_121 P.wei_121 hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end Ari_102.FiniteConfigurations.FiniteBlockFamilies
