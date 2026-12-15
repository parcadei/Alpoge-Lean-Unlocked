module

public import P.ProductTransferLeft_M99404
public import P.ExistsBoundAfterMatrixMap_M53872

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.PeriodMatrix
open Flat (half_support_integral)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem ex_le_exp_card {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → double_block_equiv) (hG : 0 < G) {v : ℝ} (wed_100 : half_support_integral y ≤ v) :
    (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  unfold FiniteVariableFamily.ex
  split_ifs
  · positivity
  · rw [FiniteVariableFamily.support_integral_log_card F M y]
    gcongr
    all_goals exact Real.log_natCast_nonneg _

theorem ex_shift_eq (a : FiniteVariableFamily) (c : double_block_equiv) : (a.shift c).ex F G = a.ex F G := by
  unfold FiniteVariableFamily.ex
  change (if a.T = 0 then _ else _) = _
  split_ifs with h
  · rfl
  · rw [FiniteVariableFamily.shift_preserves_linear_forms F a h c]

theorem contract_tensor_apply (t u : Moc_101 A) (z : ∀ v, (exi_114 s t u).X v) :
    (exi_114 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [exi_114, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, ite_mul, sum_ite_eq]

theorem contract_tensor_norm {t u : Moc_101 A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (exi_114 s t u).X v) :
    (exi_114 s t u).norm_sum_le_homogeneous_card z = t.wei_121 + u.wei_121 - s * Real.log (Fintype.card A) := by
  rw [FiniteVariableFamily.norm_sum_le_homogeneous_card, sum_eq_zero fun v _ => ?_]
  · simp only [exi_114, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def valuation_transfer_of_weights (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : Moc_101 M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  wei_121 := c

theorem weightless_point_mass_transfer (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    WeightlessPointMass (valuation_transfer_of_weights M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

private theorem trace_bound_weight_comparison {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (exi_114 s (valuation_transfer_of_weights M q c) (valuation_transfer_of_weights M q' c')).labelled_configuration_relation
      ((FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M (exi_114 s (valuation_transfer_of_weights M q c) (valuation_transfer_of_weights M q' c')).y).up
        (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · have D := weightless_point_mass_transfer M q c
    have D' := weightless_point_mass_transfer M q' c'
    rw [contract_tensor_apply]
    simp only [FiniteVariableFamily.up, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, prod_const_one, one_mul]
    split_ifs with hz
    · set nonzero_separator_spec : M := z (.inl none)
      rw [sum_eq_single nonzero_separator_spec, show (fun l => z (.inl l)) = fun _ => nonzero_separator_spec from
          funext fun l => hz (.inl l) (.inl none),
        show (fun l => z (.inr l)) = fun _ => nonzero_separator_spec from funext fun l => hz (.inr l) (.inl none),
        D.one, D'.one, one_mul]
      · exact fun ω _ h => by
          rw [D.zero ω (fun l => z (.inl l)) fun e => h (congrFun e none).symm, zero_mul]
      · simp
    · refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : (fun l => z (.inl l)) = fun _ => ω
      · by_cases h2 : (fun l => z (.inr l)) = fun _ => ω
        · exact (hz (by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2])).elim
        · rw [D'.zero ω _ h2, mul_zero]
      · rw [D.zero ω _ h1, zero_mul]
  · rw [contract_tensor_norm (t := valuation_transfer_of_weights M q c) (u := valuation_transfer_of_weights M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.up, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]
    exact le_rfl

private theorem scaled_pair_mem_segment {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : double_block_equiv) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem bounded_weight_comparison {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q']
    {q : Q → ℝ} {q' : Q' → ℝ} {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ)
    (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s) (hG : 0 < G) :
    (exi_114 s (valuation_transfer_of_weights M q (-(γ / 2 * Real.log (Fintype.card M))))
        (valuation_transfer_of_weights M q' (-(α / 2 * Real.log (Fintype.card M))))).ex F G ≤
      Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  have hV : half_support_integral (exi_114 s (valuation_transfer_of_weights M q (-(γ / 2 * Real.log (Fintype.card M))))
      (valuation_transfer_of_weights M q' (-(α / 2 * Real.log (Fintype.card M))))).y ≤
      s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    set P : Fin 4 → double_block_equiv := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
    have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
      segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
    refine (half_support_integral_mono _ P fun v => ?_).trans ?_
    · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (scaled_pair_mem_segment ⟨le_rfl, hγ⟩ s) using 1;
        convert hS 2 3 (scaled_pair_mem_segment (hq p) s) using 1;
        convert hS 0 1 (scaled_pair_mem_segment ⟨le_rfl, hα⟩ 0) using 1;
        exact hS 0 1 (scaled_pair_mem_segment (hq' p) 0)] <;>
        ext i <;> fin_cases i <;> simp [exi_114, matrix_relation_of_modular_compatibility, valuation_transfer_of_weights, FiniteVariableFamily.up]
    · rw [hP, half_support_integral_trapezoid hα hγ hs.le]
      have h1 := (square_root_quartic_bounds (x := 0 - 0) hs).2
      have h2 := (square_root_quartic_bounds (x := α - γ) hs).2
      have h3 : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by
        field_simp; ring
      have h4 : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
      linarith
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (trace_bound_weight_comparison q q' _ _) hG).trans ?_
  rw [FiniteVariableFamily.ex_up_eq_int_cast]
  refine (mul_le_mul_of_nonneg_left (ex_le_exp_card F M _ hG hV) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
def block_valuation_transfer_1 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → double_block_equiv) (c : ℝ) : Moc_101 Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  wei_121 := c

private theorem half_support_integral_translate_le {V : Type} [Fintype V] (y : V → double_block_equiv) (c : double_block_equiv) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : half_support_integral (fun v => y v + c) ≤ Real.pi * R := by
  rw [half_support_integral_translate]
  refine (half_support_integral_le_add_pi_mul y (fun _ => 0) hR fun v => ?_).trans ?_
  · rw [dist_zero_right]; exact h v
  · rw [half_support_integral_const, zero_add]

theorem norm_block_transfer_le {M Q : Type} [Fintype M] [Fintype Q] {q : Q → double_block_equiv} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(block_valuation_transfer_1 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  · simpa [block_valuation_transfer_1] using hR
  · exact hq p

theorem block_ex_le_exp {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → double_block_equiv} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (exi_114 s (block_valuation_transfer_1 M q c) (block_valuation_transfer_1 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  classical
  have hd := norm_block_transfer_le (M := M) hR hq c
  have h1 : half_support_integral (fun l => (block_valuation_transfer_1 M q c).d l + !₂[0, s]) ≤ Real.pi * R := half_support_integral_translate_le _ _ hR hd
  have h2 : half_support_integral (block_valuation_transfer_1 M q c).d ≤ Real.pi * R := by simpa using half_support_integral_translate_le _ 0 hR hd
  have h_loc_2541 : (exi_114 s (block_valuation_transfer_1 M q c) (block_valuation_transfer_1 M q c)).labelled_configuration_relation
      (((FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M fun l => (block_valuation_transfer_1 M q c).d l + !₂[0, s]).mul (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover M (block_valuation_transfer_1 M q c).d)).up
        (2 * c)) := by
    refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [contract_tensor_apply, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [contract_tensor_norm (t := block_valuation_transfer_1 M q c) (u := block_valuation_transfer_1 M q c) (fun _ _ => rfl) (fun _ _ => rfl), FiniteVariableFamily.norm_sum_le_homogeneous_card,
        sum_eq_zero fun v _ => ?_]
      · simp [block_valuation_transfer_1, FiniteVariableFamily.up, FiniteVariableFamily.mul, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover] <;> linarith
      · rcases v <;> rfl
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F h_loc_2541 hG).trans ?_
  rw [FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.exp_mul_of_sq_mul_eq_zero]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (ex_le_exp_card F M _ hG h1) (ex_le_exp_card F M _ hG h2)
    (FiniteVariableFamily.ex_nonneg F G _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem trace_extension_map_eq (e : B ≃ A) (t u : Moc_101 A) :
    (exi_114 s (t.exi_108 e) (u.exi_108 e)).ex F G = (exi_114 s t u).ex F G := by
  rw [← unit_trace_pairing_eq F s G (t.exi_108 e) (u.exi_108 e), ← unit_trace_pairing_eq F s G t u]
  exact homogeneous_test_extension_eq F e s G (fun _ => t) (fun _ => u) 1

private theorem weightless_point_mass_tail {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, Moc_101 (M i)}
    {ψ : ∀ i, M i → ∀ l, (e i).X l} (h : ∀ i, WeightlessPointMass (e i) (ψ i)) :
    (Moc_101.wei_100 e).labelled_configuration_relation (((e 0).mul (Moc_101.wei_100 fun i : Fin q => e i.succ)).exi_108
      (Fin.consEquiv M).symm) := by
  refine weight_condition_of_fiber_comparison (WeightlessPointMass.wei_100 h) ((WeightlessPointMass.mul (h 0) (WeightlessPointMass.wei_100 fun i => h i.succ)).exi_108 _) ?_ ?_
    (Fin.sum_univ_succ _).le
  · rintro ⟨i, l⟩
    right
    revert l
    exact Fin.cases (fun l => ⟨Sum.inl l, rfl⟩) (fun j l => ⟨Sum.inr ⟨j, l⟩, rfl⟩) i
  · rintro ⟨i, l⟩ β β' H
    revert l
    exact Fin.cases (fun l H => H (Sum.inl l) rfl) (fun j l H => H (Sum.inr ⟨j, l⟩) rfl) i

theorem weightless_point_mass_product (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, Moc_101 (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, WeightlessPointMass (t i) (ψ i)) (hu : ∀ i, WeightlessPointMass (u i) (ψ' i)) :
    (exi_114 s (Moc_101.wei_100 t) (Moc_101.wei_100 u)).ex F G ≤ ∏ i, (exi_114 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    haveI : Nonempty (∀ i : Fin 0, M i) := ⟨fun i => i.elim0⟩
    have hp : ∀ {e : ∀ i, Moc_101 (M i)} {φ : ∀ i, M i → ∀ l, (e i).X l},
        (∀ i, WeightlessPointMass (e i) (φ i)) → (Moc_101.wei_100 e).labelled_configuration_relation (Moc_101.finite_family_of_curried_bounds _) := fun h =>
      weight_condition_of_fiber_comparison (WeightlessPointMass.wei_100 h) (WeightlessPointMass.finite_family_of_curried_bounds _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [Moc_101.wei_100, Moc_101.finite_family_of_curried_bounds])
    rw [Fin.prod_univ_zero]
    exact (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr (hp ht) (hp hu)) hG).trans (uniform_trace_estimate_1 F hs G).le
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr (weightless_point_mass_tail ht) (weightless_point_mass_tail hu)) hG).trans ?_
    rw [trace_extension_map_eq F (Fin.consEquiv M).symm, trace_factor_mul F s G]
    exact mul_le_mul_of_nonneg_left (ih (ht := fun i => ht i.succ) (hu := fun i => hu i.succ))
      (FiniteVariableFamily.ex_nonneg F G _)

end Ari_102.FiniteConfigurations.PeriodMatrix
