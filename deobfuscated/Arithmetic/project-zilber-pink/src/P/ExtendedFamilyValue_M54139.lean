module

public import P.SumTransferNormEqAdd_M41265

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q]
  [DecidableEq Q] [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem FiniteVariableFamily.extension_exponential_bound (a : FiniteVariableFamily) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → double_block_equiv) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.variable_condition_extend v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
  · have hT : (a.variable_condition_extend v₀ c q).T = 0 := funext fun z => (hM.false (c (z (.inl v₀)))).elim
    rw [FiniteVariableFamily.ex_eq_zero_of_scale_eq_zero F G hT]
    exact mul_nonneg (a.ex_nonneg F G) (Real.exp_pos _).le
  classical
  have h := a.extension_cost_le F {v₀} (Function.update (fun _ _ => m) v₀ c)
    (fun _ _ u hu v wed_100 => by rw [mem_singleton.1 hu, mem_singleton.1 wed_100])
    (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (a.ex_nonneg F G))
  have h1 := half_support_integral_le_add_pi_mul (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) (fun _ => a.y v₀)
    hR (by
      rintro (⟨v, wed_100⟩ | p)
      · simp [mem_singleton.1 wed_100, hR]
      · simpa [dist_comm] using hq p)
  rw [half_support_integral_const] at h1
  have := half_support_integral_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have : 0 ≤ Real.log (Fintype.card M) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨m⟩))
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
  simp only [Moc_101.norm_sum_le_homogeneous_card]
  erw [Fintype.sum_sum_type]
  simp [Moc_101.scaled_pair_sum]

theorem FiniteVariableFamily.extended_family_value (a : FiniteVariableFamily) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → double_block_equiv) (z) :
    (a.variable_condition_extend v₀ c q).norm_sum_le_homogeneous_card z = a.norm_sum_le_homogeneous_card fun v => z (.inl v) := by
  simp only [FiniteVariableFamily.norm_sum_le_homogeneous_card]
  erw [Fintype.sum_sum_type]
  simp [FiniteVariableFamily.variable_condition_extend]

omit [Fintype A] in
private theorem scaled_pair_relation_transfer (s : ℝ) (t : Moc_101 B) (e : Moc_101 A) (π : C → A) (c : C → M)
    (q : Q → double_block_equiv) {q₀ : Q} (h₀ : q q₀ = 0) (k : B → C → ℚ) :
    (matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c q) k).labelled_configuration_relation ((matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c fun _ : Unit => 0) k).variable_condition_extend (M := M)
      (.inr (.inr ())) (fun x => x) q) := by
  classical
  refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization (Sum.elim (Sum.elim Sum.inl
      (Sum.elim (Sum.inr ∘ Sum.inl) fun _ => .inr (.inr q₀))) (Sum.inr ∘ Sum.inr))
    ?_ (fun _ _ => 1) ?_ (fun z => ?_) (fun z _ => ?_)
  · rintro ((l | l | ⟨⟩) | p) <;> simp [matrix_relation_of_modular_compatibility, Moc_101.scaled_pair_sum, FiniteVariableFamily.variable_condition_extend, h₀]
  · rintro ((l | l | ⟨⟩) | p) x <;> exact x
  ·
    rw [prod_const_one, one_mul]
    refine Eq.trans ?_ (ite_eq_indicator_mul (p := ∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) _).symm
    have key : ∀ α, exists_bounded_eliminant_of_invariant_family (∀ p, z (.inr (.inr p)) = c α) =
        exists_bounded_eliminant_of_invariant_family (∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) *
          exists_bounded_eliminant_of_invariant_family (∀ _ : Unit, z (.inr (.inr q₀)) = c α) := by
      intro α
      rw [← indicator_and]
      congr 1
      exact propext ⟨fun H => ⟨fun p => (H p).trans (H q₀).symm, fun _ => H q₀⟩,
        fun H p => (H.1 p).trans (H.2 ())⟩
    simp only [matrix_relation_of_modular_compatibility, Moc_101.scaled_pair_sum, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_sum]
    exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by erw [key α]; ac_rfl
  · erw [FiniteVariableFamily.extended_family_value, sum_transfer_norm_eq_add, sum_transfer_norm_eq_add, Moc_101.extended_norm_restrict, Moc_101.extended_norm_restrict]
    exact le_rfl

omit [Fintype A] in
theorem matrix_relation_ex_scaled_le (s : ℝ) (t : Moc_101 B) (e : Moc_101 A) (π : C → A) (c : C → M) (q : Q → double_block_equiv) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) :
    (matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c q) k).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (e.scaled_pair_sum π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((scaled_pair_relation_transfer s t e π c q h₀ k).ex_le_exp_mul F hG).trans
    (FiniteVariableFamily.extension_exponential_bound F _ _ _ q hR (fun p => by simpa [matrix_relation_of_modular_compatibility, Moc_101.scaled_pair_sum] using hq p) hG)

omit [Fintype A] in
open Classical in
theorem Moc_101.scaled_pair_sum_reindex (a : ι → Moc_101 A) (f : P → ι) :
    (eval_sum_elim_eq_algebra_map_mul fun p => a (f p)).Loc ((eval_sum_elim_eq_algebra_map_mul a).scaled_pair_sum (Prod.map f id) Prod.fst (eval_sum_elim_eq_algebra_map_mul a).d) := by
  let φ (x' : ∀ l, ((eval_sum_elim_eq_algebra_map_mul a).scaled_pair_sum (Prod.map f id) Prod.fst (eval_sum_elim_eq_algebra_map_mul a).d).X l) :
      ∀ o, (eval_sum_elim_eq_algebra_map_mul fun p => a (f p)).X o :=
    Option.rec (motive := fun o => (eval_sum_elim_eq_algebra_map_mul fun p => a (f p)).X o) (x' (.inr none)) fun r =>
      if x' (.inr (some ⟨f r.1, r.2⟩)) = r.1 then x' (.inl (some ⟨f r.1, r.2⟩)) else none
  have hφ (p : P) (y : ∀ l, (a (f p)).X l) :
      φ (Sum.rec (exists_map_of_aeval_eq_zero_iff a (f p) y) fun _ => p) = exists_map_of_aeval_eq_zero_iff _ p y := by
    refine (configuration_domain_iff (a := fun p => a (f p)) (i := p) y).2 ⟨rfl, fun j l hj => ?_, fun l => ?_⟩
    · exact ite_eq_right_iff.2 fun h => (hj h.symm).elim
    · exact (ite_eq_left_iff.2 fun h => (h rfl).elim).trans (initial_term_some y l)
  refine Loc.transfer_of_finite_expansion (P := fun ω : P × A => ∀ l, (a (f ω.1)).X l)
    (fun ω y => Sum.rec (exists_map_of_aeval_eq_zero_iff a (f ω.1) y) fun _ => ω.1) (fun ω y => (a (f ω.1)).T ω.2 y)
    (fun ω x' => ?_) (K := fun x x' => exists_bounded_eliminant_of_invariant_family (x = φ x')) ?_ (fun ω x => ?_) fun ω x y _ hK => ?_
  · change exists_bounded_eliminant_of_invariant_family _ * (eval_sum_elim_eq_algebra_map_mul a).T (f ω.1, ω.2) _ = _
    erw [transfer_sum_apply, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← indicator_and]
    congr 2
    exact propext ⟨fun h => funext (Sum.rec (fun l => congrFun h.2 l) h.1),
      by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩
  · refine block_kernel_compatible_forall (fun j => (eval_sum_elim_eq_algebra_map_mul fun p => a (f p)).d j) (fun j x x' => x j = φ x' j)
      (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun _ _ => funext_iff
    rcases j with _ | ⟨p, l⟩
    · simp only [φ, h none rfl, h' (.inr none) rfl]
    · simp only [φ, h _ rfl, h' (.inr (some ⟨f p, l⟩)) rfl, h' (.inl (some ⟨f p, l⟩)) rfl]
  · rw [transfer_sum_apply]
    exact sum_congr rfl fun y _ => by rw [hφ]
  · rw [indicator_ne_zero_iff, hφ] at hK
    subst hK
    erw [norm_initial_eq, extended_norm_restrict]
    exact (norm_initial_eq (a := a) y).ge

omit [Fintype B] in
theorem Moc_101.local_generators_reindex (a : ι → Moc_101 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((eval_sum_elim_eq_algebra_map_mul a).scaled_pair_sum (Prod.map f id) Prod.fst fun _ : Unit => 0).polynomial_expression_bound_map_of_monomials
      fun β α => c α.1 * k β (Prod.map f id α)).Loc ((eval_sum_elim_eq_algebra_map_mul a).polynomial_expression_bound_map_of_monomials k) := by
  classical
  refine Loc.block_function_transfer (fun x l => x (.inl l)) (fun l x₁ x₂ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * exists_bounded_eliminant_of_invariant_family (x (.inl none) = f (x (.inr ()))))
    (block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := 0) fun x₁ x₂ _ _ h _ => by simp only [h (.inl none) rfl, h (.inr ()) rfl])
    (fun β x => ?_) fun β x _ => (extended_norm_restrict (eval_sum_elim_eq_algebra_map_mul a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  change ∑ α : P × A, c α.1 * k β (Prod.map f id α) * (exists_bounded_eliminant_of_invariant_family (∀ u : Unit, x (.inr u) = α.1) *
      (eval_sum_elim_eq_algebra_map_mul a).T (Prod.map f id α) fun l => x (.inl l)) =
    c (x (.inr ())) * exists_bounded_eliminant_of_invariant_family (x (.inl none) = f (x (.inr ()))) *
      ∑ ω, k β ω * (eval_sum_elim_eq_algebra_map_mul a).T ω fun l => x (.inl l)
  erw [sum_eq_fiber_sum, Fintype.sum_prod_type, Fintype.sum_eq_single (show P from x (.inr ()))
    fun p hp => sum_eq_zero fun α _ => by rw [indicator_of_not fun h => hp (h ()).symm]; ring]
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [indicator_of_true h, mul_one, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [indicator_of_true fun _ => rfl]
    simp only [h, one_mul, mul_assoc]
    rfl
  · rw [indicator_of_not h, mul_zero, zero_mul]
    refine sum_eq_zero fun α _ => ?_
    rw [Prod.map_apply, configuration_zero_of_label_ne (ω := (f (x (.inr ())), id α)) (z := fun l => x (.inl l)) h]
    ring

theorem matrix_transfer_reindex (s : ℝ) (t : Moc_101 B) (a : ι → Moc_101 A) (f : P → ι) (c : P → ℚ)
    (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  classical
  have hq : ∀ o, ‖(Moc_101.eval_sum_elim_eq_algebra_map_mul a).d o‖ ≤ R := by
    rintro (_ | ⟨i, l⟩)
    · simpa [Moc_101.eval_sum_elim_eq_algebra_map_mul] using hR
    · exact ha i l
  refine ((siegel_step_of_modular_compatibility t ((Moc_101.scaled_pair_sum_reindex a f).polynomial_expression_bound_map_of_monomials _)).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG).trans ?_
  refine (matrix_relation_ex_scaled_le F s t _ _ _ _ (q₀ := none) rfl _ hR hq hG).trans ?_
  gcongr
  exact (siegel_step_of_modular_compatibility t (Moc_101.local_generators_reindex a f c k)).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG

theorem matrix_relation_norm_bound (s : ℝ) (t : Moc_101 B) (a : ι → Moc_101 A) (a' : ι' → Moc_101 A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').labelled_configuration_relation (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (matrix_relation_of_modular_compatibility s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  have ext (Φ : ι × ι' → ℚ) (hΦ : ∀ x, q x.1 x.2 = 0 → Φ x = 0) : ∑ x : P, Φ x.1 = ∑ x, Φ x :=
    (sum_subtype (univ.filter fun x : ι × ι' => q x.1 x.2 ≠ 0) (by simp) Φ).symm.trans
      (sum_filter_of_ne fun x _ hx h0 => hx (hΦ x h0))
  have hc := transfer_matrix_comparison s t (Moc_101.eval_sum_elim_eq_algebra_map_mul a') id (Prod.map (fun p : P => p.1.2) id)
    (k' := fun β α => q α.1.1.1 α.1.1.2 * k β (Prod.map (fun p : P => p.1.1) id α))
    (k := fun β α => ∑ i, k β (i, α.2) * q i α.1) fun g => sum_congr rfl fun β _ => by
      simp only [Fintype.sum_prod_type, Prod.map_apply, id, sum_mul]
      refine (ext (fun x => ∑ a, q x.1 x.2 * k β (x.1, a) * g β (x.2, a))
        fun x h0 => by simp [h0]).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  have exh_100 : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Fintype.card_subtype_le _)
  rw [← hc]
  calc _ ≤ _ := (siegel_step_of_modular_compatibility _ ((Moc_101.product_local_reindex a' fun p : P => p.1.2).polynomial_expression_bound_map_of_monomials _)).prime_degree_bounds_map_cast_int_matrix.ex_le_exp_mul F hG
    _ ≤ _ := (modular_configuration_relation .refl (Moc_101.labelled_configuration_congr fun p : P => h _ _ p.2) _).ex_le_exp_mul F hG
    _ ≤ _ := matrix_transfer_reindex F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left exh_100 (mul_nonneg Real.pi_pos.le hR)) hG.le)) (FiniteVariableFamily.ex_nonneg F G _)

end Ari_102.FiniteConfigurations
