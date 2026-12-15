module

public import P.ProductTransferLeft_M99404
public import P.ExistsBoundAfterMatrixMap_M53872

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix
open Flat (half_support_integral)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem ex_le_exp_quotient (a : FiniteVariableFamily) : a.ex F G ≤ Real.exp (a.is_analytic_over_of_involution_preserving F / G) := by
  unfold FiniteVariableFamily.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem ex_le_exp_card {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → double_block_equiv)
    (hG : 0 < G) {v : ℝ} (wed_100 : half_support_integral y ≤ v) : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (ex_le_exp_quotient F _).trans ?_
  rw [FiniteVariableFamily.support_integral_log_card]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem ex_shift_eq (a : FiniteVariableFamily) (c : double_block_equiv) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [FiniteVariableFamily.shift_preserves_linear_forms F a h])).trans (ite_eq_right h).symm

theorem contract_tensor_apply (t u : Moc_101 A) (z : ∀ v, (exi_114 s t u).X v) :
    (exi_114 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [exi_114, FiniteVariableFamily.up, matrix_relation_of_modular_compatibility, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem contract_tensor_norm {t u : Moc_101 A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0) (z : ∀ v, (exi_114 s t u).X v) :
    (exi_114 s t u).norm_sum_le_homogeneous_card z = t.wei_121 + u.wei_121 - s * Real.log (Fintype.card A) := by
  have : ∑ v, (exi_114 s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [FiniteVariableFamily.norm_sum_le_homogeneous_card, this, zero_add]
  rfl

open Classical in
def valuation_transfer_of_weights (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : Moc_101 M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  wei_121 := c

theorem weightless_point_mass_transfer (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    WeightlessPointMass (valuation_transfer_of_weights M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem trace_bound_weight_comparison {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (exi_114 s (valuation_transfer_of_weights M q c) (valuation_transfer_of_weights M q' c')).labelled_configuration_relation
      ((FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M (exi_114 s (valuation_transfer_of_weights M q c) (valuation_transfer_of_weights M q' c')).y).up (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, contract_tensor_apply]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((weightless_point_mass_transfer M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (exi_114 s (valuation_transfer_of_weights M q c) (valuation_transfer_of_weights M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((weightless_point_mass_transfer M q c).zero _ _) ((weightless_point_mass_transfer M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [contract_tensor_norm (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.up, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, valuation_transfer_of_weights])

private theorem scaled_pair_mem_segment {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : double_block_equiv) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem bounded_weight_comparison {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (exi_114 s (valuation_transfer_of_weights M q (-(γ / 2 * Real.log (Fintype.card M)))) (valuation_transfer_of_weights M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (trace_bound_weight_comparison q q' _ _) hG).trans ?_
  set P : Fin 4 → double_block_equiv := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : double_block_equiv) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (scaled_pair_mem_segment ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : double_block_equiv) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (scaled_pair_mem_segment ha 0)
  have hV : half_support_integral P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, half_support_integral_trapezoid hα hγ hs.le]
    have h₁ := (square_root_quartic_bounds (x := 0 - 0) hs).2
    have h₂ := (square_root_quartic_bounds (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [FiniteVariableFamily.ex_up_eq_int_cast]
  refine (mul_le_mul_of_nonneg_left (ex_le_exp_card F M _ hG ((half_support_integral_mono _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [exi_114, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, valuation_transfer_of_weights]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [exi_114, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, valuation_transfer_of_weights]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def block_valuation_transfer_1 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → double_block_equiv) (c : ℝ) : Moc_101 Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  wei_121 := c

private theorem half_support_integral_translate_le {V : Type} [Fintype V] (y : V → double_block_equiv) (c : double_block_equiv) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    half_support_integral (fun v => y v + c) ≤ Real.pi * R := by
  have := half_support_integral_le_add_pi_mul y (fun _ => 0) hR fun v => by simpa using h v
  rwa [half_support_integral_const, zero_add, ← half_support_integral_translate y c] at this

theorem norm_block_transfer_le {M Q : Type} [Fintype M] [Fintype Q] {q : Q → double_block_equiv} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(block_valuation_transfer_1 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem block_ex_le_exp {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → double_block_equiv} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (exi_114 s (block_valuation_transfer_1 M q c) (block_valuation_transfer_1 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (exi_114 s (block_valuation_transfer_1 M q c) (block_valuation_transfer_1 M q c)).labelled_configuration_relation
      (((FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M fun l => (block_valuation_transfer_1 M q c).d l + !₂[0, s]).mul
        (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M fun l => (block_valuation_transfer_1 M q c).d l + 0)).up (2 * c)) := by
    refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, contract_tensor_apply, Fintype.sum_unique]
      rfl
    · rw [contract_tensor_norm (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [FiniteVariableFamily.norm_sum_le_homogeneous_card, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [FiniteVariableFamily.up, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, FiniteVariableFamily.mul, block_valuation_transfer_1, two_mul]
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F h hG).trans ?_
  rw [FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero]
  have h₁ := fun c' => ex_le_exp_card F M _ hG (half_support_integral_translate_le _ c' hR (norm_block_transfer_le (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (FiniteVariableFamily.ex_nonneg _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem trace_extension_map_eq (e : B ≃ A) (t u : Moc_101 A) :
    (exi_114 s (t.exi_108 e) (u.exi_108 e)).ex F G = (exi_114 s t u).ex F G := by
  rw [← unit_trace_pairing_eq, ← unit_trace_pairing_eq, homogeneous_test_extension_eq F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem weightless_point_mass_tail {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, Moc_101 (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, WeightlessPointMass (e i) (ψ i)) :
    (Moc_101.wei_100 e).labelled_configuration_relation (((e 0).mul (Moc_101.wei_100 fun i : Fin q => e i.succ)).exi_108 (Fin.consEquiv M).symm) := by
  refine weight_condition_of_fiber_comparison (WeightlessPointMass.wei_100 h) (((h 0).mul (WeightlessPointMass.wei_100 fun i : Fin q => h i.succ)).exi_108 _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).wei_121).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem weightless_point_mass_product (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, Moc_101 (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, WeightlessPointMass (t i) (ψ i)) (hu : ∀ i, WeightlessPointMass (u i) (ψ' i)) :
    (exi_114 s (Moc_101.wei_100 t) (Moc_101.wei_100 u)).ex F G ≤ ∏ i, (exi_114 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, Moc_101 (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, WeightlessPointMass (e i) (ψ i)) →
        (Moc_101.wei_100 e).labelled_configuration_relation (Moc_101.finite_family_of_curried_bounds _) := fun h =>
      weight_condition_of_fiber_comparison (WeightlessPointMass.wei_100 h) (WeightlessPointMass.finite_family_of_curried_bounds _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [Moc_101.wei_100, Moc_101.finite_family_of_curried_bounds])
    refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [uniform_trace_estimate_1 F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr (weightless_point_mass_tail ht) (weightless_point_mass_tail hu)) hG).trans ?_
    rw [trace_extension_map_eq, trace_factor_mul, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (FiniteVariableFamily.ex_nonneg _ _ _)

end Ari_102.FiniteConfigurations.PeriodMatrix
