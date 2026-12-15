module

public import P.ExpAdAndNegEq_M84477

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixBounds

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : FilteredMatrixGauge C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem filtered_bound_sum_type (b : R) (a : μ ⊕ ι → C) :
    r.filtered_matrix_bound (fun _ : Unit => b) a ≤ r.filtered_matrix_bound (fun _ : Unit => b) (a ∘ .inl) + r.filtered_matrix_bound (fun _ : Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod : (Matrix.of fun (_ : Unit) (_ : Unit ⊕ Unit) => (1 : ℚ)) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row

theorem filtered_bound_reindex (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.filtered_matrix_bound (fun _ : Unit => b) a + ∑ m, r.tendsto_of_flat_valuation_transfer b (a (e m)) ≤
      r.filtered_matrix_bound (fun _ : Unit => b) (a ∘ e) + ∑ i, r.tendsto_of_flat_valuation_transfer b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.filtered_matrix_bound (fun _ : Unit => b) (a ∘ E) = r.filtered_matrix_bound (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.exists_integral_reindexing (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := filtered_bound_sum_type r b (a ∘ E)
  have h3 := r.matrix_norm_le_sum (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.tendsto_of_flat_valuation_transfer b (a i) = ∑ m, r.tendsto_of_flat_valuation_transfer b (a (e m)) + ∑ i, r.tendsto_of_flat_valuation_transfer b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold FilteredMatrixGauge.filtered_matrix_bound at h2 ⊢
  linarith
end rank

theorem valuation_weight_shift {C R : Type} {r : FinitelyGeneratedRelAlgClosedBase C R} (hr : r.MatrixNormScaling) (b : Tag R) (c : C) (h : ℝ) :
    r.tendsto_of_flat_valuation_transfer b ⟨c, h⟩ = Real.exp h * r.tendsto_of_flat_valuation_transfer b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, FilteredMatrixGauge.tendsto_of_flat_valuation_transfer] using key

def local_variable_family {A : Type} [Fintype A] (l : ℝ) (c : Moc_101 A) (n : ℕ) : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests l (fun _ : Unit => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds A)
    (fun i : Fin (n + 1) => Moc_101.wei_100 fun p => if p = i then Moc_101.finite_family_of_curried_bounds A else c) fun _ _ => 1

def valuation_variable_family {A : Type} [Fintype A] (l : ℝ) (c : Moc_101 A) (β : ℝ) : FiniteVariableFamily :=
  homogeneous_zero_of_linear_tests l (fun _ : Unit => Moc_101.finite_family_of_curried_bounds A) (fun o : Bool => if o then c.up β else Moc_101.finite_family_of_curried_bounds A) fun _ _ => 1

def relation_generator_set {A P : Type} [Fintype A] [Fintype P] (c : Moc_101 A) (f : P → Bool) : Moc_101 (P → A) :=
  Moc_101.wei_100 fun p => if f p then c else Moc_101.finite_family_of_curried_bounds A

theorem transfer_indicator_apply {A P : Type} [Fintype A] [Fintype P] (c : Moc_101 A) (f : P → Bool) (l β : ℝ) :
    (relation_generator_set c f).up (l * ∑ p, if f p then β else 0) =
      Moc_101.wei_100 fun p => if f p then c.up (l * β) else Moc_101.finite_family_of_curried_bounds A := by
  rw [relation_generator_set, mul_sum, ← transfer_sum_up]
  congr 1
  funext p
  cases f p <;> simp [up_zero]

theorem finite_cover_card_bound {A P : Type} [Fintype A] [Fintype P] (c : Moc_101 A) (f : P → Bool) :
    (relation_generator_set c f).inv_product_pos_and_le_inv_mul_pow ≤ Fintype.card P * c.inv_product_pos_and_le_inv_mul_pow := by
  refine (Moc_101.cover_product_le_sum _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [finite_family_cover_eq_zero] using c.valuation_cover_nonneg
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, Moc_101 (𝒜 σ)}

theorem tendsto_trace_coordinates {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (exi_114 l (Moc_101.finite_family_of_curried_bounds _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (exi_114 l (Moc_101.wei_100 fun _ : ι => Moc_101.finite_family_of_curried_bounds (𝒜 σ)) (relation_generator_set (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [relation_generator_set, trace_bound_product_formula]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (uniform_trace_estimate_1 F hl.le l).symm)
  · exact hP

theorem tendsto_matrix_family_estimate (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).inv_product_pos_and_le_inv_mul_pow) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (exi_114 l (Moc_101.finite_family_of_curried_bounds _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (valuation_variable_family l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (local_variable_family l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have h_loc_14439 := tendsto_trace_coordinates F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := eventually_trace_bounded F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => relation_generator_set (c σ) f)
    (fun (_ : Unit) σ => Moc_101.wei_100 fun _ : Fin (n + 1) => Moc_101.finite_family_of_curried_bounds (𝒜 σ))
    (fun f => squeeze_zero (fun _ => Moc_101.valuation_cover_nonneg _) (fun σ => finite_cover_card_bound _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => Moc_101.valuation_cover_nonneg _) (fun σ => Moc_101.cover_product_le_sum _) (by simp [finite_family_cover_eq_zero]))
    fun f _ => ⟨_, (h_loc_14439 f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have bounded_field_representation_one (f) : r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [valuation_weight_shift hshift, tendsto_nhds_unique (hr.tendsto_of_flat_valuation_transfer F f ()) (h_loc_14439 f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have szp_100 : ∑ f, r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [bounded_field_representation_one]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [bounded_field_representation_one, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have h_loc_15676 : T ^ (n + 1) ≤ r.filtered_matrix_bound (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := weighted_product_linear_tests F (P := Fin (n + 1)) l hl (Moc_101.finite_family_of_curried_bounds (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else Moc_101.finite_family_of_curried_bounds _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, up_zero, a, transfer_indicator_apply, valuation_variable_family] using h
  refine ⟨r.filtered_matrix_bound (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [up_zero, local_variable_family, relation_generator_set, e]
  · have height_linear_forms_le : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := filtered_bound_reindex r ⟨(), 0⟩ a he
    rw [szp_100, hsome, height_linear_forms_le] at split
    rw [Real.exp_nat_mul] at hcol
    unfold FilteredMatrixGauge.filtered_matrix_bound at split h_loc_15676 ⊢
    linarith

theorem polynomial_growth_inequality {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have h_ne_zero_368 : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one h_ne_zero_368).2 hn
  have h_loc_14360 : u * Q = n + 1 := div_mul_cancel₀ _ h_ne_zero_368.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) h_ne_zero_368.le (by linarith) (n + 1)
  have upper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have h1 : 1 + 1 / Q ≤ Real.exp (1 / Q) := by linarith [Real.add_one_le_exp (1 / Q)]
    have h2 : Real.exp (1 / Q) ^ (n + 1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q ^ (n + 1) * Real.exp (1 / Q) ^ (n + 1) := by gcongr
      _ ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
          rw [h2]
          gcongr
          linarith
  have expand : Q ^ (n + 1) * (1 + u + u ^ 2) = Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [← h_loc_14360]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have ten_101 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end Ari_102.FiniteConfigurations.FiniteMatrixBounds
