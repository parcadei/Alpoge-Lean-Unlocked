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
theorem index_eq_of_nonzero_sum {a : FiniteVariableFamily} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (scaled_pair_sum a v₀ c n k).T z ≠ 0) : lie_102 c (z v₀) = k ∧ exists_uniform_valuation_bound_of_is_algebraic n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem siegel_generator_step_pow (n : ℕ) (k : M → ℕ) : (scaled_pair_sum a v₀ c n k).SiegelGeneratorStep (pow a n) := by
  refine SiegelGeneratorStep.comparison_of_reindex_on_support (a := scaled_pair_sum a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, lie_102 c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (index_eq_of_nonzero_sum hz).1

theorem scaled_pair_degree_le (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (scaled_pair_sum a v₀ c n k).T ≠ 0) :
    (scaled_pair_sum a v₀ c n k).is_analytic_over_of_involution_preserving F ≤ n * a.is_analytic_over_of_involution_preserving F :=
  (SiegelGeneratorStep.linear_forms_le_twice_bound F (siegel_generator_step_pow a v₀ c n k) h).trans_eq (linear_forms_pow F ha n)

theorem weight_reweight_variable (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.reweight_variable v₀ g).norm_sum_le_homogeneous_card x = a.norm_sum_le_homogeneous_card x + g (x v₀) := by
  have : (a.reweight_variable v₀ g).norm_sum_le_homogeneous_card x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.wei_121 := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), norm_sum_le_homogeneous_card, add_right_comm]

variable [Fintype M]

theorem extended_pair_degree_eq_sum (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (scaled_pair_sum a v₀ c n k).T ≠ 0) :
    (scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n k).is_analytic_over_of_involution_preserving F = (scaled_pair_sum a v₀ c n k).is_analytic_over_of_involution_preserving F + ∑ m, k m * g m := by
  classical
  have h_le_3987 (z : ∀ v, Fin n → a.X v) (hz : (scaled_pair_sum a v₀ c n k).T z ≠ 0) :
      (pow (a.reweight_variable v₀ fun x => g (c x)) n).norm_sum_le_homogeneous_card z = (pow a n).norm_sum_le_homogeneous_card z + ∑ m, k m * g m := by
    refine (norm_pow_eq_sum ..).trans <| (sum_congr rfl fun i _ => weight_reweight_variable a v₀ _ _).trans ?_
    rw [sum_add_distrib, norm_pow_eq_sum, sum_eq_sum_mul_multiplicity_1 c (z v₀) g, (index_eq_of_nonzero_sum hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n k).SiegelGeneratorStep ((scaled_pair_sum a v₀ c n k).up (∑ m, k m * g m)) :=
    SiegelGeneratorStep.comparison_of_reindex_on_support (a := scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((h_le_3987 z hz).trans (add_assoc ..)).le
  have h2 : ((scaled_pair_sum a v₀ c n k).up (∑ m, k m * g m)).SiegelGeneratorStep (scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n k) :=
    SiegelGeneratorStep.comparison_of_reindex_on_support (b := scaled_pair_sum (a.reweight_variable v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((h_le_3987 z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (SiegelGeneratorStep.linear_forms_le_twice_bound F h1 h) (SiegelGeneratorStep.linear_forms_le_twice_bound F h2 h)).trans (add_assoc ..).symm

variable (Y : M → FiniteVariableFamily)

theorem composite_weight_sum (z : ∀ v, (a.substitute_variable_family v₀ c Y).X v) : (a.substitute_variable_family v₀ c Y).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).wei_121 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.substitute_variable_family v₀ c Y).norm_sum_le_homogeneous_card z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.substitute_variable_family v₀ c Y).wt v (z v) + a.wei_121 := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (weight_reweight_variable a v₀ (fun x => (Y (c x)).wei_121) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.substitute_variable_family v₀ c Y).X v}

theorem pattern (hz : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(exi_113 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ exi_113 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := index_eq_of_nonzero_sum hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [specializes_mem_fiber]
  exact partial_assignment_ne_none_iff (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(exi_113 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, ValuationExtensionWithFrame (exi_113 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem weighted_product_inl_factor : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).T z =
    (scaled_pair_sum a v₀ c n k).T (fun v => z (.inl v)) * (wei_100 fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (prod_partial_assignment_value Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem extended_pair_norm_eq_add : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).norm_sum_le_homogeneous_card z =
    (scaled_pair_sum a v₀ c n k).norm_sum_le_homogeneous_card (fun v => z (.inl v)) + (wei_100 fun m => pow (Y m) (k m)).norm_sum_le_homogeneous_card ξ := by
  refine (norm_pow_eq_sum (a.substitute_variable_family v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => composite_weight_sum a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (norm_pow_eq_sum a n _).symm (sum_weights_eq_weighted_product Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem scaled_pair_product_step :
    ((scaled_pair_sum a v₀ c n k).mul (wei_100 fun m => pow (Y m) (k m))).SiegelGeneratorStep (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.substitute_variable_family v₀ c Y).X v} (hz : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, ValuationExtensionWithFrame P h (z (.inr p)) ξ) :
      ValuationExtensionWithFrame (exi_113 (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = exi_113 (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.valuation_extension_ne_none_iff i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine SiegelGeneratorStep.common_placement_uniqueness ⟨(a.substitute_variable_family v₀ c Y).V, (a.substitute_variable_family v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, ValuationExtensionWithFrame P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, ValuationExtensionWithFrame P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((weighted_product_inl_factor _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((extended_pair_norm_eq_add _ hc).trans <| Eq.symm <| (product_family_value ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.valuation_extension_unique_1 h2
  · have h : ∀ m, #(exi_113 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (index_eq_of_nonzero_sum (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => exists_valuation_extension_2 (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.substitute_variable_family v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (weighted_product_inl_factor (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def canonical_variable_family : FiniteVariableFamily := a.variable_condition_extend v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem right_coordinate_eq_comp {x : ∀ v, Fin n → (canonical_variable_family a v₀ c Y).X v}
    (hx : (scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (index_eq_of_nonzero_sum hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem canonical_pair_eval_restrict {x : ∀ v, Fin n → (canonical_variable_family a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).T x = (scaled_pair_sum a v₀ c n k).T fun v => x (.inl v) := by
  have h : exists_uniform_valuation_bound_of_is_algebraic n (canonical_variable_family a v₀ c Y).T x = exists_uniform_valuation_bound_of_is_algebraic n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem canonical_pair_sum_apply (x : ∀ v, Fin n → (canonical_variable_family a v₀ c Y).X v) :
    (scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).norm_sum_le_homogeneous_card x = (scaled_pair_sum a v₀ c n k).norm_sum_le_homogeneous_card fun v => x (.inl v) := by
  classical
  exact (norm_pow_eq_sum _ n x).trans ((sum_congr rfl fun i _ => extended_family_value ..).trans (norm_pow_eq_sum a n _).symm)

theorem substituted_pair_step : (scaled_pair_sum (a.substitute_variable_family v₀ c Y) (.inl v₀) c n k).SiegelGeneratorStep
    ((scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).mul (wei_100 fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.substitute_variable_family v₀ c Y).X v} {x : ∀ v, Fin n → (canonical_variable_family a v₀ c Y).X v}
      (hx : (scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, ValuationExtensionWithFrame (exi_113 (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, ValuationExtensionWithFrame (exi_113 (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [right_coordinate_eq_comp hx, e] at hξ
  refine SiegelGeneratorStep.common_placement_uniqueness ⟨(a.substitute_variable_family v₀ c Y).V, (a.substitute_variable_family v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, ValuationExtensionWithFrame (exi_113 (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, ValuationExtensionWithFrame (exi_113 (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, ValuationExtensionWithFrame (exi_113 μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(exi_113 (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (lie_102 c) (hA (.inl v₀))).symm.trans (index_eq_of_nonzero_sum h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(weighted_product_inl_factor h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (canonical_pair_eval_restrict (right_coordinate_eq_comp h0)).trans (congrArg _ e),
      ((extended_pair_norm_eq_add h hc).trans <| Eq.symm <| (product_family_value ..).trans <| congrArg (· + _) <|
        (canonical_pair_sum_apply ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (right_coordinate_eq_comp (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (right_coordinate_eq_comp (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.valuation_extension_unique
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => exists_coordinates_of_support (h p.1) (hp p)
    let x : ∀ v, Fin n → (canonical_variable_family a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((weighted_product_inl_factor h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (canonical_pair_eval_restrict (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem weighted_product_pow_ne_zero : (wei_100 fun m => pow (Y m) (k m)).T ≠ 0 := product_coordinate_ne_zero fun m => siegel_pow_ne_zero (hY m) _

theorem weighted_product_degree_eq_sum : (wei_100 fun m => pow (Y m) (k m)).is_analytic_over_of_involution_preserving F = ∑ m, k m * (Y m).is_analytic_over_of_involution_preserving F :=
  (linear_forms_sum F _ fun m => siegel_pow_ne_zero (hY m) _).trans (sum_congr rfl fun m _ => linear_forms_pow F (hY m) _)

include ha

theorem substitute_variable_ne_zero : (a.substitute_variable_family v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (partial_assignment_value_single (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem linear_forms_le_substitution : (a.reweight_variable v₀ fun x => (Y (c x)).is_analytic_over_of_involution_preserving F).is_analytic_over_of_involution_preserving F ≤ (a.substitute_variable_family v₀ c Y).is_analytic_over_of_involution_preserving F := by
  refine linear_forms_le_of_scaled_bounds F (a := a.reweight_variable v₀ fun x => (Y (c x)).is_analytic_over_of_involution_preserving F) ha v₀ c fun n k h => ?_
  have h0 := mul_ne_zero_of_regular (a := scaled_pair_sum a v₀ c n k) h (weighted_product_pow_ne_zero k hY)
  have hs := scaled_pair_product_step a v₀ c Y n k
  have h1 := (SiegelGeneratorStep.linear_forms_le_twice_bound F hs h0).trans (scaled_pair_degree_le F _ _ _ (substitute_variable_ne_zero v₀ c ha hY) (SiegelGeneratorStep.local_factor_congruence hs h0))
  rw [degree_mul_of_ne_zero F (a := scaled_pair_sum a v₀ c n k) h (weighted_product_pow_ne_zero k hY), weighted_product_degree_eq_sum F k hY] at h1
  exact (extended_pair_degree_eq_sum F a v₀ c (fun m => (Y m).is_analytic_over_of_involution_preserving F) h).trans_le h1

theorem linear_forms_substitution_eq :
    (a.substitute_variable_family v₀ c Y).is_analytic_over_of_involution_preserving F ≤ ((canonical_variable_family a v₀ c Y).reweight_variable (.inl v₀) fun x => (Y (c x)).is_analytic_over_of_involution_preserving F).is_analytic_over_of_involution_preserving F := by
  have hB : (canonical_variable_family a v₀ c Y).T ≠ 0 := by
    classical
    exact SiegelGeneratorStep.local_factor_congruence (siegel_generator_step_extend ..) ha
  refine linear_forms_le_of_scaled_bounds F (substitute_variable_ne_zero v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := substituted_pair_step a v₀ c Y n k
  have h0 : (scaled_pair_sum (canonical_variable_family a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    SiegelGeneratorStep.local_factor_congruence hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := SiegelGeneratorStep.linear_forms_le_twice_bound F hs h
  rw [degree_mul_of_ne_zero F h0 (weighted_product_pow_ne_zero k hY), weighted_product_degree_eq_sum F k hY] at h1
  exact (h1.trans_eq (extended_pair_degree_eq_sum F _ _ _ (fun m => (Y m).is_analytic_over_of_involution_preserving F) h0).symm).trans
    (scaled_pair_degree_le F ((canonical_variable_family a v₀ c Y).reweight_variable (.inl v₀) fun x => (Y (c x)).is_analytic_over_of_involution_preserving F) (.inl v₀) c hB h0)

omit ha hY in
theorem reweight_extend_generator_step {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → double_block_equiv) (g : a.X v₀ → ℝ) :
    ((a.variable_condition_extend v₀ c q).reweight_variable (.inl v₀) g).SiegelGeneratorStep ((a.reweight_variable v₀ g).variable_condition_extend v₀ c q) :=
  SiegelGeneratorStep.comparison_of_reindex_on_support (a := (a.variable_condition_extend v₀ c q).reweight_variable (.inl v₀) g) (b := (a.reweight_variable v₀ g).variable_condition_extend v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((weight_reweight_variable ..).trans <| Eq.symm <| (extended_family_value (a.reweight_variable v₀ g) v₀ c q z).trans <| (weight_reweight_variable ..).trans <|
      congrArg (· + _) (extended_family_value a v₀ c q z).symm).le

end Ari_102.FiniteConfigurations.FiniteFamilies_4
