module

public import P.SumTransferNormEqAdd_M41265

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem FiniteVariableFamily.extension_exponential_bound (a : FiniteVariableFamily) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → double_block_equiv) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.variable_condition_extend v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [FiniteVariableFamily.ex_eq_zero_of_parameter_zero F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (FiniteVariableFamily.ex_nonneg F G a) (Real.exp_pos _).le
  have h := FiniteVariableFamily.extension_cost_le F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v wed_100 => by rw [mem_singleton.1 hu, mem_singleton.1 wed_100]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁ : half_support_integral (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) ≤ Real.pi * R := by
    refine (half_support_integral_le_add_pi_mul _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [half_support_integral_const, zero_add])
    rintro (⟨v, wed_100⟩ | p)
    · simpa [mem_singleton.1 wed_100] using hR
    · exact hq p
  have h₂ := half_support_integral_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := FiniteVariableFamily.ex_nonneg F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

def Moc_101.scaled_pair_sum (e : Moc_101 A) (π : C → A) (c : C → M) (q : Q → double_block_equiv) : Moc_101 C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  sum_index_eq := Sum.rec e.sum_index_eq fun _ => inferInstance
  T γ z := exists_bounded_eliminant_of_invariant_family (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  wei_121 := e.wei_121

omit [Fintype A] [Fintype C] in
theorem Moc_101.extended_norm_restrict (e : Moc_101 A) (π : C → A) (c : C → M) (q : Q → double_block_equiv) (z) :
    (e.scaled_pair_sum π c q).norm_sum_le_homogeneous_card z = e.norm_sum_le_homogeneous_card fun l => z (.inl l) := by
  refine congrArg (· + e.wei_121) ((Fintype.sum_sum_type fun l => (e.scaled_pair_sum π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

theorem FiniteVariableFamily.extended_family_value (a : FiniteVariableFamily) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → double_block_equiv) (z) :
    (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card fun v => z (.inl v) := by
  refine congrArg (· + a.wei_121) ((Fintype.sum_sum_type fun l => (a.variable_condition_extend v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

omit [Fintype A] in
private theorem scaled_pair_relation_transfer (s : ℝ) (t : Moc_101 B) (e : Moc_101 A) (π : C → A) (c : C → M) (q : Q → double_block_equiv) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) : (matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c q) k).labelled_configuration_relation
      ((matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c fun _ : Unit => 0) k).variable_condition_extend (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((ite_eq_indicator_mul _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((indicator_and _ _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((sum_transfer_norm_eq_add ..).trans (Eq.symm ((FiniteVariableFamily.extended_family_value ..).trans ((sum_transfer_norm_eq_add ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((Moc_101.extended_norm_restrict ..).trans (Moc_101.extended_norm_restrict e π c q fun l => z (.inr l)).symm)

omit [Fintype A] in
theorem matrix_relation_ex_scaled_le (s : ℝ) (t : Moc_101 B) (e : Moc_101 A) (π : C → A) (c : C → M) (q : Q → double_block_equiv) {q₀ : Q} (h₀ : q q₀ = 0)
    (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) : (matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c q) k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((scaled_pair_relation_transfer s t e π c q h₀ k).ex_le_exp_mul F hG).trans
    (FiniteVariableFamily.extension_exponential_bound F (M := M) (matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c fun _ : Unit => 0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)

omit [Fintype A] in
open Classical in
theorem Moc_101.scaled_pair_sum_reindex (a : ι → Moc_101 A) (f : P → ι) :
    (eval_sum_elim_eq_algebra_map_mul fun p => a (f p)).Loc ((eval_sum_elim_eq_algebra_map_mul a).scaled_pair_sum (Prod.map f id) Prod.fst (eval_sum_elim_eq_algebra_map_mul a).d) := by
  let n (p : P) (y : ∀ l, (a (f p)).X l) : ∀ l, ((eval_sum_elim_eq_algebra_map_mul a).scaled_pair_sum (Prod.map f id) Prod.fst (eval_sum_elim_eq_algebra_map_mul a).d).X l :=
    Sum.rec (exists_map_of_aeval_eq_zero_iff a (f p) y) fun _ => p
  let φ (x : ∀ l, ((eval_sum_elim_eq_algebra_map_mul a).scaled_pair_sum (Prod.map f id) Prod.fst (eval_sum_elim_eq_algebra_map_mul a).d).X l) : ∀ o, (eval_sum_elim_eq_algebra_map_mul fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y) : φ (n p y) = exists_map_of_aeval_eq_zero_iff (fun p => a (f p)) p y := (configuration_domain_iff _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (initial_term_some y l)⟩
  refine Loc.transfer_of_finite_expansion (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (block_kernel_compatible_forall (eval_sum_elim_eq_algebra_map_mul fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, transfer_sum_apply]) fun ω x y _ h => ?_
  · refine (congrArg _ (transfer_sum_apply ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((indicator_and _ _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p : P) (c : Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (indicator_ne_zero_iff.1 h).trans (hφ _ _)
    exact ((norm_initial_eq (a := fun p => a (f p)) y).trans ((extended_norm_restrict ..).trans (norm_initial_eq y)).symm).le

omit [Fintype B] in
theorem Moc_101.local_generators_reindex (a : ι → Moc_101 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((eval_sum_elim_eq_algebra_map_mul a).scaled_pair_sum (Prod.map f id) Prod.fst fun _ : Unit => 0).polynomial_expression_bound_map_of_monomials fun β α => c α.1 * k β (Prod.map f id α)).Loc
      ((eval_sum_elim_eq_algebra_map_mul a).polynomial_expression_bound_map_of_monomials k) := by
  refine Loc.block_function_transfer (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * exists_bounded_eliminant_of_invariant_family (x (.inl none) = f (x (.inr ()))))
    (block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (extended_norm_restrict (eval_sum_elim_eq_algebra_map_mul a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (sum_eq_fiber_sum a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (indicator_of_not fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (indicator_of_true fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [indicator_of_true h, mul_one, mul_assoc, h]
    rfl
  · rw [indicator_of_not h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (configuration_zero_of_label_ne h)

theorem matrix_transfer_reindex (s : ℝ) (t : Moc_101 B) (a : ι → Moc_101 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  refine ((pair_step_of_loc (Moc_101.Loc.exists_root_reflection_matrix t) (Moc_101.scaled_pair_sum_reindex a f) _).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG).trans
    ((matrix_relation_ex_scaled_le F s t _ _ _ (Moc_101.eval_sum_elim_eq_algebra_map_mul a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((siegel_step_of_modular_compatibility t (Moc_101.local_generators_reindex a f c k)).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l

theorem matrix_relation_norm_bound (s : ℝ) (t : Moc_101 B) (a : ι → Moc_101 A) (a' : ι' → Moc_101 A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').labelled_configuration_relation (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG : 0 < G) : (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  let k' : B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2 * k β (α.1.1.1, α.2)
  have e : (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a') fun β α => ∑ i, k β (i, α.2) * q i α.1) =
      matrix_relation_of_modular_compatibility s t ((Moc_101.eval_sum_elim_eq_algebra_map_mul a').exi_108 (Prod.map (fun p : P => p.1.2) id)) k' := by
    refine (transfer_matrix_comparison s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g : ι × ι' → ℚ) : ∑ p : P, q p.1.1 p.1.2 * g p.1 = ∑ p : ι × ι', q p.1 p.2 * g p := by
      rw [← sum_subtype (univ.filter fun p : ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2 * g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p : P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω) * f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω) * f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (pair_step_of_loc (s := s) (Moc_101.Loc.exists_root_reflection_matrix t) (Moc_101.product_local_reindex a' fun p : P => p.1.2) k').prime_degree_bounds_map_cast_int_matrix
  have h₂ := modular_configuration_relation (s := s) (Relation.ReflTransGen.refl (a := t)) (Moc_101.labelled_configuration_congr fun p : P => h _ _ p.2) k'
  have h₃ := matrix_transfer_reindex F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄ : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := FiniteVariableFamily.ex_nonneg F G (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k)
  rw [e]
  refine ((h₁.trans h₂).ex_le_exp_mul F hG).trans (h₃.trans ?_)
  gcongr

end Ari_102.FiniteConfigurations
