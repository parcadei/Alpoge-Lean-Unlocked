module

public import P.ExistsFiniteFiberOffExceptionalSet_M32705
public import P.ExtendedFamilyValue_M00772

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteFamilies_4
open FiniteVariableFamily
open Flat (half_support_integral)
variable (F : Flat) (a : FiniteVariableFamily) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem index_eq_of_nonzero_sum {a : FiniteVariableFamily} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ}
    {z : ∀ v, Fin n → a.X v} (hz : (scaled_pair_sum a v₀ c n k).T z ≠ 0) : lie_102 c (z v₀) = k ∧ exists_uniform_valuation_bound_of_is_algebraic n a.T z ≠ 0 :=
        by
  dsimp only [scaled_pair_sum] at hz
  split_ifs at hz with h
  exacts [⟨h, hz⟩, absurd rfl hz]

theorem scaled_pair_degree_le (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (scaled_pair_sum a v₀ c n k).T ≠ 0) :
    (scaled_pair_sum a v₀ c n k).is_analytic_over_of_involution_preserving F ≤ n * a.is_analytic_over_of_involution_preserving F :=
  (SiegelGeneratorStep.linear_forms_le_twice_bound F (SiegelGeneratorStep.comparison_of_reindex_on_support (a := scaled_pair_sum a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, lie_102 c (h ▸ x) = k) (fun _ x => x) (fun _ hz => ite_eq_left (hz v₀
        rfl))
    (fun _ hz v wed_100 => by subst v; exact (index_eq_of_nonzero_sum hz).1) fun _ _ => le_rfl) h).trans (linear_forms_pow F
        ha n).le

theorem weight_reweight_variable (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.reweight_variable v₀ g).norm_sum_le_homogeneous_card x = a.norm_sum_le_homogeneous_card x + g (x v₀) :=
    by
  show ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.wei_121 = ∑ v, a.wt v (x v) +
      a.wei_121 + _
  rw [sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _)]
  ring

variable [Fintype M]

theorem extended_pair_degree_eq_sum (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (scaled_pair_sum a v₀ c n k).T ≠ 0) :
    (scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n k).is_analytic_over_of_involution_preserving F = (scaled_pair_sum a v₀ c n k).is_analytic_over_of_involution_preserving F + ∑ m, k m * g m := by
  have e (z : ∀ v, Fin n → a.X v) (hz : (scaled_pair_sum a v₀ c n k).T z ≠ 0) :
      (scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n k).norm_sum_le_homogeneous_card z = ((scaled_pair_sum a v₀ c n k).up (∑ m, k m * g
          m)).norm_sum_le_homogeneous_card z := by
    rw [show ((scaled_pair_sum a v₀ c n k).up _).norm_sum_le_homogeneous_card z = (pow a n).norm_sum_le_homogeneous_card z + _ from (add_assoc _ _ _).symm]
    change (pow (a.reweight_variable v₀ fun x => g (c x)) n).norm_sum_le_homogeneous_card z = _
    rw [norm_pow_eq_sum]
    refine (norm_pow_eq_sum (a.reweight_variable v₀ fun x => g (c x)) n z).trans ?_
    refine (sum_congr rfl fun i _ => weight_reweight_variable a v₀ (fun x => g (c x)) fun v => z v i).trans ?_
    rw [sum_add_distrib, sum_eq_sum_mul_multiplicity_1 c (z v₀) g, (index_eq_of_nonzero_sum hz).1]
    simp only [mul_comm]
  have s₁ : (scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n k).SiegelGeneratorStep ((scaled_pair_sum a v₀ c n k).up (∑ m, k m * g
      m)) :=
    SiegelGeneratorStep.comparison_of_reindex_on_support id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).le
  have s₂ : ((scaled_pair_sum a v₀ c n k).up (∑ m, k m * g m)).SiegelGeneratorStep (scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n
      k) :=
    SiegelGeneratorStep.comparison_of_reindex_on_support id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).ge
  exact le_antisymm ((SiegelGeneratorStep.linear_forms_le_twice_bound F s₁ h).trans_eq (add_assoc _ _ _).symm)
    ((add_assoc _ _ _).trans_le (SiegelGeneratorStep.linear_forms_le_twice_bound F s₂ h))

variable (Y : M → FiniteVariableFamily)

theorem composite_weight_sum (z : ∀ v, (a.substitute_variable_family v₀ c Y).X v) : (a.substitute_variable_family v₀ c Y).norm_sum_le_homogeneous_card z =
    a.norm_sum_le_homogeneous_card (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).wei_121 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have e := weight_reweight_variable a v₀ (fun x => (Y (c x)).wei_121) fun v => z (.inl v)
  refine (congrArg (· + a.wei_121) (Fintype.sum_sum_type fun v => (a.substitute_variable_family v₀ c Y).wt v (z v))).trans ?_
  exact (add_right_comm _ _ _).trans ((congrArg (· + _) e).trans (add_assoc _ _ _))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.substitute_variable_family v₀ c Y).X v}

theorem pattern (hz : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(exi_113 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ exi_113 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := index_eq_of_nonzero_sum hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  exact (partial_assignment_ne_none_iff (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ _)))
      p).trans
    (specializes_mem_fiber (ω := fun i => c (z (.inl v₀) i))).symm

private theorem valuation_extension_congr {A n k} {P P' : Finset (Fin n)} {h : #P = k} {h' : #P' = k} {η : _ →
    Option A}
    {ξ} (e : P = P') (hc : ValuationExtensionWithFrame P h η ξ) : ValuationExtensionWithFrame P' h' η ξ := by
  subst e; exact hc

private theorem matrix_group_data_comparison (hz : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).T z ≠ 0) {ω : Fin n → M}
    (hω : ∀ i, c (z (.inl v₀) i) = ω i) {p P} {hP : #P = k p.1} {ξ}
    (hc : ValuationExtensionWithFrame P hP (z (.inr p)) ξ) : P = exi_113 ω p.1 := by
  ext i
  exact (hc.valuation_extension_ne_none_iff i).symm.trans (((pattern hz).2 p i).trans (by simp only [specializes_mem_fiber, hω]))

variable (h : ∀ m, #(exi_113 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, ValuationExtensionWithFrame (exi_113 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem weighted_product_inl_factor : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).T z =
    (scaled_pair_sum a v₀ c n k).T (fun v => z (.inl v)) * (wei_100 fun m => pow (Y m) (k m)).T ξ := by
  have hk : lie_102 c (z (.inl v₀)) = k := funext h
  simp only [exists_uniform_valuation_bound_of_is_algebraic, ite_eq_left hk, FiniteVariableFamily.substitute_variable_family, prod_mul_distrib]
  congr 1
  exact prod_partial_assignment_value Y h hc

theorem extended_pair_norm_eq_add : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).norm_sum_le_homogeneous_card z =
    (scaled_pair_sum a v₀ c n k).norm_sum_le_homogeneous_card (fun v => z (.inl v)) + (wei_100 fun m => pow (Y m) (k m)).norm_sum_le_homogeneous_card ξ := by
  refine (norm_pow_eq_sum (a.substitute_variable_family v₀ c Y) n z).trans ((sum_congr rfl fun i _ => composite_weight_sum a v₀ c Y
      _).trans ?_)
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (norm_pow_eq_sum a n _).symm (sum_weights_eq_weighted_product Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem scaled_pair_product_step :
    ((scaled_pair_sum a v₀ c n k).mul (wei_100 fun m => pow (Y m) (k m))).SiegelGeneratorStep (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n
        k) := by
  refine SiegelGeneratorStep.common_placement_uniqueness ⟨(a.substitute_variable_family v₀ c Y).V, (a.substitute_variable_family v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl v)
      | .inr p => ∃ P h, ValuationExtensionWithFrame P h (x' (.inr p)) (x (.inr p)),
    by rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only <;> rw [h _ rfl, h' _ rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have hc p : ValuationExtensionWithFrame (exi_113 (fun i => c (x' (.inl v₀) i)) p.1) ((pattern hx').1 p.1) (x' (.inr p)) (x
        (.inr p)) := by
      obtain ⟨P, hP, hc⟩ := hA (.inr p)
      exact valuation_extension_congr (matrix_group_data_comparison hx' (fun _ => rfl) hc) hc
    have e : (fun v => x' (.inl v)) = fun v => x (.inl v) := funext fun v => (hA (.inl v)).symm
    rw [weighted_product_inl_factor _ hc, extended_pair_norm_eq_add _ hc, e, product_family_value]
    exact ⟨rfl, le_rfl⟩
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl v) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl v) := fun v => hA₂ (.inl v)
    funext v
    rcases v with v | p
    · rw [← e₁, ← e₂]
    · obtain ⟨P₁, hP₁, hc₁⟩ := hA₁ (.inr p)
      obtain ⟨P₂, hP₂, hc₂⟩ := hA₂ (.inr p)
      obtain rfl := matrix_group_data_comparison (ω := fun i => c (x (.inl v₀) i)) h₁ (fun i => by rw [e₁]) hc₁
      obtain rfl := matrix_group_data_comparison (ω := fun i => c (x (.inl v₀) i)) h₂ (fun i => by rw [e₂]) hc₂
      exact hc₁.valuation_extension_unique_1 hc₂
  · intro x hx
    have hk : ∀ m, #(exi_113 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (index_eq_of_nonzero_sum (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => exists_valuation_extension_2 (hk p.1) (x (.inr p))
    let x' : ∀ v, Fin n → (a.substitute_variable_family v₀ c Y).X v := fun s => match s with
      | .inl v => x (.inl v)
      | .inr p => η p
    refine ⟨x', ?_, fun s => ?_⟩
    · rw [weighted_product_inl_factor (z := x') hk hη]; exact hx
    · rcases s with v | p
      exacts [rfl, ⟨_, _, hη p⟩]

open Classical in
def canonical_variable_family : FiniteVariableFamily := a.variable_condition_extend v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem right_coordinate_eq_comp {x : ∀ v, Fin n → (canonical_variable_family a v₀ c Y).X v}
    (hx : (scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  funext i
  by_contra eva_108
  exact prod_ne_zero_iff.1 (index_eq_of_nonzero_sum hx).2 i (mem_univ _) (ite_eq_right fun h' => eva_108 (h' p))

variable {a v₀ c Y n k} in
theorem canonical_pair_eval_restrict {x : ∀ v, Fin n → (canonical_variable_family a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).T x = (scaled_pair_sum a v₀ c n k).T fun v => x (.inl v) := by
  dsimp only [scaled_pair_sum]
  congr 1
  exact prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i

open Classical in
theorem canonical_pair_sum_apply (x : ∀ v, Fin n → (canonical_variable_family a v₀ c Y).X v) :
    (scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).norm_sum_le_homogeneous_card x = (scaled_pair_sum a v₀ c n k).norm_sum_le_homogeneous_card fun v => x (.inl v) :=
  (norm_pow_eq_sum (canonical_variable_family a v₀ c Y) n x).trans ((sum_congr rfl fun _ _ => extended_family_value a v₀ c _ _).trans
    (norm_pow_eq_sum a n _).symm)

theorem substituted_pair_step : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).SiegelGeneratorStep
    ((scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).mul (wei_100 fun m => pow (Y m) (k m))) := by
  refine SiegelGeneratorStep.common_placement_uniqueness ⟨(a.substitute_variable_family v₀ c Y).V, (a.substitute_variable_family v₀ c Y).y, id, Sum.elim id Sum.inr, fun _ =>
      rfl,
    by rintro ((v | p) | p) <;> rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl (.inl v))
      | .inr p => ∃ h, ValuationExtensionWithFrame (exi_113 (x' (.inl (.inr p))) p.1) h (x (.inr p)) (x' (.inr p)),
    by
      rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only
      · rw [h _ rfl, h' (.inl (.inl v)) rfl]
      · rw [h _ rfl, h' (.inl (.inr p)) rfl, h' (.inr p) rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have e : ∀ v, x (.inl v) = x' (.inl (.inl v)) := fun v => hA (.inl v)
    have hs := right_coordinate_eq_comp (left_ne_zero_of_mul hx')
    have hk : ∀ m, #(exi_113 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun ((e v₀).symm ▸ (index_eq_of_nonzero_sum (left_ne_zero_of_mul hx')).1)
    have hc p : ValuationExtensionWithFrame (exi_113 (fun i => c (x (.inl v₀) i)) p.1) (hk p.1) (x (.inr p)) (x' (.inr p)) :=
        by
      obtain ⟨h, hc⟩ := hA (.inr p)
      refine valuation_extension_congr ?_ hc
      rw [hs p, ← e]
      rfl
    have e' := funext e
    refine ⟨?_, ?_⟩
    · rw [weighted_product_inl_factor hk hc, e']
      exact congrArg (· * _) (canonical_pair_eval_restrict (x := fun v => x' (.inl v)) hs).symm
    · rw [extended_pair_norm_eq_add hk hc, product_family_value, e']
      exact (congrArg (· + _) (canonical_pair_sum_apply a v₀ c Y n k fun v => x' (.inl v)).symm).le
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl (.inl v)) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl (.inl v)) := fun v => hA₂ (.inl v)
    have s₁ := right_coordinate_eq_comp (left_ne_zero_of_mul h₁)
    have s₂ := right_coordinate_eq_comp (left_ne_zero_of_mul h₂)
    funext v
    rcases v with (v | p) | p
    · rw [← e₁, ← e₂]
    · rw [s₁, s₂, ← e₁, ← e₂]
    · obtain ⟨h₁', hc₁⟩ := hA₁ (.inr p)
      obtain ⟨h₂', hc₂⟩ := hA₂ (.inr p)
      have component_mul_projection_apply : exi_113 (x₁ (.inl (.inr p))) p.1 = exi_113 (x₂ (.inl (.inr p))) p.1 := by
        rw [s₁ p, s₂ p, ← e₁, ← e₂]
      exact (valuation_extension_congr component_mul_projection_apply hc₁).valuation_extension_unique hc₂
  · intro x hx
    obtain ⟨hk, hpat⟩ := pattern hx
    choose ξ hξ using fun p : Σ m, (Y m).V => exists_coordinates_of_support (hk p.1) (hpat p)
    let x' : ∀ v, ((scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).mul (wei_100 fun m => pow (Y m) (k m))).X v
        :=
      fun s => match s with
        | .inl (.inl v) => x (.inl v)
        | .inl (.inr _) => fun i => c (x (.inl v₀) i)
        | .inr p => ξ p
    refine ⟨x', ?_, fun s => ?_⟩
    · have := weighted_product_inl_factor hk hξ ▸ hx
      exact (congrArg (· * _) (canonical_pair_eval_restrict (x := fun v => x' (.inl v)) fun _ => rfl)).trans_ne this
    · rcases s with v | p
      exacts [rfl, ⟨hk p.1, hξ p⟩]

private theorem pow_parameter_ne_zero {b : FiniteVariableFamily} (hb : b.T ≠ 0) (m : ℕ) : (pow b m).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨fun v _ => x v, by simp only [exists_uniform_valuation_bound_of_is_algebraic, prod_const]; exact pow_ne_zero _ hx⟩

private theorem left_parameter_ne_zero_of_mul {b b' : FiniteVariableFamily} (h : (b.mul b').T ≠ 0) : b.T ≠ 0 := fun h0 =>
  h (funext fun x => show b.T _ * _ = 0 by rw [h0]; exact zero_mul _)

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem weighted_product_pow_ne_zero : (wei_100 fun m => pow (Y m) (k m)).T ≠ 0 :=
  product_coordinate_ne_zero fun m => pow_parameter_ne_zero (hY m) _

theorem weighted_product_degree_eq_sum : (wei_100 fun m => pow (Y m) (k m)).is_analytic_over_of_involution_preserving F = ∑ m, k m * (Y m).is_analytic_over_of_involution_preserving F :=
  (linear_forms_sum F _ fun m => pow_parameter_ne_zero (hY m) _).trans (sum_congr rfl fun m _ => linear_forms_pow F (hY m) _)

include ha

theorem substitute_variable_ne_zero : (a.substitute_variable_family v₀ c Y).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose y hy using fun m => Function.ne_iff.1 (hY m)
  classical
  refine Function.ne_iff.2 ⟨fun s => match s with
    | .inl v => x v
    | .inr p => if p.1 = c (x v₀) then some (y p.1 p.2) else none, ?_⟩
  exact (congrArg (a.T x * ·) (partial_assignment_value_single (x := y _) (fun j l hj => ite_eq_right hj)
    fun l => ite_eq_left rfl)).trans_ne (_root_.mul_ne_zero hx (hy _))

theorem linear_forms_le_substitution : (a.reweight_variable v₀ fun x => (Y (c x)).is_analytic_over_of_involution_preserving F).is_analytic_over_of_involution_preserving F ≤ (a.substitute_variable_family v₀ c Y).is_analytic_over_of_involution_preserving F := by
  refine linear_forms_le_of_scaled_bounds F (a := a.reweight_variable v₀ fun x => (Y (c x)).is_analytic_over_of_involution_preserving F) ha v₀ c fun n k h => ?_
  replace h : (scaled_pair_sum a v₀ c n k).T ≠ 0 := h
  have hm := FiniteFamilies_4.mul_ne_zero_of_regular h (weighted_product_pow_ne_zero k hY)
  have hs := scaled_pair_product_step a v₀ c Y n k
  refine (extended_pair_degree_eq_sum F a v₀ c (fun m => (Y m).is_analytic_over_of_involution_preserving F) h).trans_le ?_
  rw [← weighted_product_degree_eq_sum F k hY, ← degree_mul_of_ne_zero F h (weighted_product_pow_ne_zero k hY)]
  exact (SiegelGeneratorStep.linear_forms_le_twice_bound F hs hm).trans
    (scaled_pair_degree_le F (a.substitute_variable_family v₀ c Y) (.inl v₀) c (substitute_variable_ne_zero v₀ c ha hY) (SiegelGeneratorStep.local_factor_congruence hs hm))

theorem linear_forms_substitution_eq :
    (a.substitute_variable_family v₀ c Y).is_analytic_over_of_involution_preserving F ≤ ((canonical_variable_family a v₀ c Y).reweight_variable (.inl v₀) fun x => (Y (c x)).is_analytic_over_of_involution_preserving F).is_analytic_over_of_involution_preserving F := by
  refine linear_forms_le_of_scaled_bounds F (substitute_variable_ne_zero v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := substituted_pair_step a v₀ c Y n k
  have hl := left_parameter_ne_zero_of_mul (SiegelGeneratorStep.local_factor_congruence hs h)
  refine (SiegelGeneratorStep.linear_forms_le_twice_bound F hs h).trans ?_
  rw [degree_mul_of_ne_zero F hl (weighted_product_pow_ne_zero k hY), weighted_product_degree_eq_sum F k hY, ← extended_pair_degree_eq_sum F (canonical_variable_family a v₀ c Y)
      (.inl v₀) c (fun m => (Y m).is_analytic_over_of_involution_preserving F) hl]
  have ht : (canonical_variable_family a v₀ c Y).T ≠ 0 := by classical exact SiegelGeneratorStep.local_factor_congruence (siegel_generator_step_extend a v₀ c _) ha
  exact scaled_pair_degree_le F ((canonical_variable_family a v₀ c Y).reweight_variable (.inl v₀) fun x => (Y (c x)).is_analytic_over_of_involution_preserving F) (.inl v₀) c ht hl

omit ha hY in
theorem reweight_extend_generator_step {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → double_block_equiv) (g : a.X v₀ → ℝ) :
    ((a.variable_condition_extend v₀ c q).reweight_variable (.inl v₀) g).SiegelGeneratorStep ((a.reweight_variable v₀ g).variable_condition_extend v₀ c q) :=
  SiegelGeneratorStep.comparison_of_reindex_on_support id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
      trivial)
    fun z _ => ((weight_reweight_variable (a.variable_condition_extend v₀ c q) (.inl v₀) g z).trans ((congrArg (· + _) (extended_family_value a v₀ c
        q z)).trans
      ((weight_reweight_variable a v₀ g _).symm.trans (extended_family_value (a.reweight_variable v₀ g) v₀ c q z).symm))).le

end Ari_102.FiniteConfigurations.FiniteFamilies_4
