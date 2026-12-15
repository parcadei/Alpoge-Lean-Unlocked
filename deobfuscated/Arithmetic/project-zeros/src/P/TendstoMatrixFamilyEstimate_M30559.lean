module

public import P.ExpAdAndNegEq_M84477

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixBounds

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : FilteredMatrixGauge C R) {ι μ : Type} [Fintype ι]
  [Fintype μ]

theorem filtered_bound_sum_type (b : R) (a : μ ⊕ ι → C) :
    r.filtered_matrix_bound (fun _ : Unit => b) a ≤
      r.filtered_matrix_bound (fun _ : Unit => b) (a ∘ .inl) + r.filtered_matrix_bound (fun _ : Unit => b) (a ∘ .inr) := by
  have hb := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr)
    (fun _ _ => 1) (fun _ _ => 1) 0).1
  have hr := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b)
    (Sum.elim (a ∘ .inl) (a ∘ .inr)) (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1)
    (Matrix.of fun _ _ => 1) (by rintro _ (_ | _) _ <;> exact le_rfl)
  have hm : (Matrix.of fun _ _ => 1 : Matrix Unit (Unit ⊕ Unit) ℚ) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) =
      fun (_ : Unit) (_ : μ ⊕ ι) => (1 : ℚ) := by
    ext _ (_ | _) <;> simp [Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
  rw [hm, hb, Sum.elim_comp_inl_inr] at hr
  unfold FilteredMatrixGauge.filtered_matrix_bound
  exact_mod_cast hr

theorem filtered_bound_reindex (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.filtered_matrix_bound (fun _ : Unit => b) a + ∑ m, r.tendsto_of_flat_valuation_transfer b (a (e m)) ≤
      r.filtered_matrix_bound (fun _ : Unit => b) (a ∘ e) + ∑ i, r.tendsto_of_flat_valuation_transfer b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hE : r.filtered_matrix_bound (fun _ : Unit => b) a = r.filtered_matrix_bound (fun _ : Unit => b) (a ∘ E) :=
    congrArg NNReal.toReal (r.exists_integral_reindexing (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _)).symm
  have hl (m : μ) : E (.inl m) = e m := by simp [E]
  have h1 := filtered_bound_sum_type r b (a ∘ E)
  have h2 := r.matrix_norm_le_sum (fun _ : Unit => b) (a ∘ E ∘ Sum.inr) fun _ _ => 1
  have h3 : ∑ i, r.tendsto_of_flat_valuation_transfer b (a i) = ∑ m, r.tendsto_of_flat_valuation_transfer b (a (e m)) + ∑ j, r.tendsto_of_flat_valuation_transfer b (a (E (.inr j))) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]; simp [E]
  simp only [Finset.univ_unique, Finset.sum_singleton] at h2
  unfold FilteredMatrixGauge.filtered_matrix_bound at *
  rw [hE]
  simp only [Function.comp_def, hl] at h1 h2 ⊢
  linarith
end rank

theorem valuation_weight_shift {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} (hr : r.MatrixNormScaling) (b : Tag R) (c : C) (h : ℝ) :
    r.tendsto_of_flat_valuation_transfer b ⟨c, h⟩ = Real.exp h * r.tendsto_of_flat_valuation_transfer b ⟨c, 0⟩ := by
  have := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [FilteredMatrixGauge.tendsto_of_flat_valuation_transfer, Function.comp_def, Tag.up] using this

def local_variable_family {A : Type} [Fintype A] (l : ℝ) (c : Moc_101 A) (n : ℕ) : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests l (fun _ : Unit => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds A)
    (fun i : Fin (n + 1) => Moc_101.wei_100 fun p => if p = i then Moc_101.finite_family_of_curried_bounds A else c) fun _ _ => 1

def valuation_variable_family {A : Type} [Fintype A] (l : ℝ) (c : Moc_101 A) (β : ℝ) : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests l (fun _ : Unit => Moc_101.finite_family_of_curried_bounds A) (fun o : Bool => if o then c.up β else Moc_101.finite_family_of_curried_bounds A)
    fun _ _ => 1

def relation_generator_set {A P : Type} [Fintype A] [Fintype P] (c : Moc_101 A) (f : P → Bool) : Moc_101 (P → A) :=
  Moc_101.wei_100 fun p => if f p then c else Moc_101.finite_family_of_curried_bounds A

theorem transfer_indicator_apply {A P : Type} [Fintype A] [Fintype P] (c : Moc_101 A) (f : P → Bool) (l β : ℝ) :
    (relation_generator_set c f).up (l * ∑ p, if f p then β else 0) =
      Moc_101.wei_100 fun p => if f p then c.up (l * β) else Moc_101.finite_family_of_curried_bounds A := by
  rw [mul_sum, relation_generator_set, ← transfer_sum_up]
  congr 1; funext p
  cases f p <;> simp [Moc_101.up, Moc_101.finite_family_of_curried_bounds]

theorem finite_cover_card_bound {A P : Type} [Fintype A] [Fintype P] (c : Moc_101 A) (f : P → Bool) :
    (relation_generator_set c f).inv_product_pos_and_le_inv_mul_pow ≤ Fintype.card P * c.inv_product_pos_and_le_inv_mul_pow := by
  refine (Moc_101.cover_product_le_sum _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [Moc_101.inv_product_pos_and_le_inv_mul_pow, Moc_101.finite_family_of_curried_bounds] using c.valuation_cover_nonneg
  · exact le_rfl

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, Moc_101 (𝒜 σ)}

theorem tendsto_trace_coordinates {ι : Type} [Fintype ι] [DecidableEq ι]
    (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hP : Tendsto (fun σ => (exi_114 l (Moc_101.finite_family_of_curried_bounds _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (exi_114 l (Moc_101.wei_100 fun _ : ι => Moc_101.finite_family_of_curried_bounds (𝒜 σ)) (relation_generator_set (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [relation_generator_set, trace_bound_product_formula]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · refine tendsto_const_nhds.congr' (hA.mono fun σ h => ?_)
    have := h
    simp [uniform_trace_estimate_1 F hl.le]
  · simpa using hP

theorem tendsto_matrix_family_estimate (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).inv_product_pos_and_le_inv_mul_pow) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (exi_114 l (Moc_101.finite_family_of_curried_bounds _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (valuation_variable_family l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (local_variable_family l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤
        Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have hu : binary_lattice_criterion (𝒰 : Filter S) fun (f : Fin (n + 1) → Bool) σ => relation_generator_set (c σ) f := fun f =>
    squeeze_zero (fun _ => Moc_101.valuation_cover_nonneg _) (fun σ => finite_cover_card_bound (c σ) f)
      (by simpa using hc.const_mul (Fintype.card (Fin (n + 1)) : ℝ))
  have ht : binary_lattice_criterion (𝒰 : Filter S)
      fun (_ : Unit) σ => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds (𝒜 σ) :=
    fun _ => squeeze_zero (fun _ => Moc_101.valuation_cover_nonneg _)
      (fun _ => (Moc_101.cover_product_le_sum _).trans (by simp [Moc_101.inv_product_pos_and_le_inv_mul_pow, Moc_101.finite_family_of_curried_bounds])) tendsto_const_nhds
  obtain ⟨r, hr, hs⟩ := eventually_trace_bounded F 𝒰 hl _ _ hu ht fun f _ =>
    ⟨_, (tendsto_trace_coordinates F 𝒰 hA hl hP f).eventually_le_const (lt_add_one _)⟩
  set Q := Real.exp β * P
  obtain ⟨a, ha⟩ : ∃ a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool),
      ∀ f, a f = ⟨f, ∑ p, if f p then β else 0⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → Fin (n + 1) → Bool, ∀ i p, e i p = !decide (p = i) :=
    ⟨_, fun _ _ => rfl⟩
  have bounded_field_representation_one (f) : r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ (a f) = ∏ p, if f p then Q else 1 := by
    have h := flat_valuation_transfer.tendsto_of_flat_valuation_transfer (𝒜 := fun σ => Fin (n + 1) → 𝒜 σ) (r := r)
      (u := fun (f : Fin (n + 1) → Bool) σ => relation_generator_set (c σ) f)
      (t := fun (_ : Unit) σ => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds (𝒜 σ)) F hr f ()
    rw [ha, valuation_weight_shift hs, tendsto_nhds_unique h (tendsto_trace_coordinates F 𝒰 hA hl hP f), Real.exp_sum,
      ← prod_mul_distrib]
    congr 1; funext p; cases f p <;> simp [Q]
  have hcol (i) : r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ (a (e i)) = Q ^ n := by
    rw [bounded_field_representation_one, Fin.prod_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
  have szp_100 : ∑ f, r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ (a f) = (Q + 1) ^ (n + 1) := by
    simp only [bounded_field_representation_one]
    rw [← Fintype.prod_sum fun (_ : Fin (n + 1)) (o : Bool) => if o then Q else 1]
    simp [add_comm]
  have hT' : T ^ (n + 1) ≤ r.filtered_matrix_bound (fun _ : Unit => ⟨(), 0⟩) a := by
    have h := hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1
    simp only [ha, mul_zero, neg_zero, up_zero, transfer_indicator_apply] at h
    refine le_of_tendsto_of_tendsto' (hT.pow (n + 1)) h fun σ => ?_
    have := weighted_product_linear_tests F (P := Fin (n + 1)) l hl (Moc_101.finite_family_of_curried_bounds (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else Moc_101.finite_family_of_curried_bounds (𝒜 σ)
    rw [Fintype.card_fin] at this
    exact this
  have hN := hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1
  simp only [mul_zero, neg_zero, up_zero] at hN
  refine ⟨r.filtered_matrix_bound (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, hN.congr fun σ => ?_, ?_⟩
  · simp only [local_variable_family, relation_generator_set, he, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
  have hshift : r.filtered_matrix_bound (fun _ : Unit => ⟨(), 0⟩) (a ∘ e) =
      Real.exp β ^ n * r.filtered_matrix_bound (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩ := by
    have hae : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := funext fun i => by
      simp only [Function.comp, ha, Tag.up, zero_add, Tag.mk.injEq, true_and]
      rw [Fin.sum_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
    rw [hae, ← Real.exp_nat_mul]; exact hs.col _ _ _ _
  have commuting_matrix_polynomial_relation := filtered_bound_reindex r ⟨(), 0⟩ a (e := e) fun i j h => by simpa [he] using congrFun h i
  rw [hshift, szp_100] at commuting_matrix_polynomial_relation
  simp only [hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at commuting_matrix_polynomial_relation
  push_cast at commuting_matrix_polynomial_relation
  linarith

theorem polynomial_growth_inequality {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P)
    (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  have hQ : 0 < E * P := mul_pos hE hP
  set Q := E * P with h_loc_7783
  set u := ((n : ℝ) + 1) / Q
  have hu : u * Q = n + 1 := div_mul_cancel₀ _ hQ.ne'
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hQ).2 hn
  have hei_109 : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    have := pow_add_mul_le_add_pow hQ.le (by linarith) (b := T - Q) (n + 1)
    simpa using this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 + 1 / Q) ^ (n + 1) ≤ Real.exp u := by
    calc (1 + 1 / Q) ^ (n + 1) ≤ Real.exp (1 / Q) ^ (n + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / Q)]
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; push_cast; ring
  have height_linear_forms_le : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have e : (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
      rw [← mul_pow]; field_simp
    rw [e]; gcongr
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu1)).2]
  have e1 : Q ^ (n + 1) * (1 + u + u ^ 2) =
      Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [pow_succ]; linear_combination (Q ^ n * (1 + u)) * hu
  have e2 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q - u) := by
    rw [h_loc_7783, mul_pow]; ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  rw [e2]
  nlinarith

end Ari_102.FiniteConfigurations.FiniteMatrixBounds
