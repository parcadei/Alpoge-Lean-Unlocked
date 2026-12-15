module

public import P.ExistsBoundAfterMatrixMap_M14708
public import P.ExistsFiniteInfimumWitness_M22381

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousMatrixOperators
open int_102 int_102.Sub MonotoneSubspacePair
variable {C R : Type} {r r' : FinitelyGeneratedRelAlgClosedBase C R} (ρ : MonotoneSubspacePair r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem coordinate_le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem mul_lower_le_error (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem high_option (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (coordinate_le_high ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => coordinate_le_high ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (coordinate_le_high ρ a i)]

theorem low_option_1 (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (mul_lower_le_error ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => mul_lower_le_error ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (mul_lower_le_error ρ b k)]

theorem unit_family_action_eq (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem low_const_unit (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem regular_upper_le_sup {u u₀ : C} (h : r.regular_function_pair_condition u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← high_low_pairing ρ, ← high_low_pairing ρ, high_option, high_option, unit_family_action_eq, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← unit_family_action_eq, high_low_pairing]; exact ENNReal.coe_ne_top
  rw [← ρ.M.rel_sup_right_1, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.rel_sup_right_1, ρ.M.rel_sup_right_1] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem inf_high_le_regular_kernel {τ t₀ : R} (h : r.regular_parameter_condition τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← high_low_pairing ρ, ← high_low_pairing ρ, low_option_1, low_option_1, low_const_unit, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← low_const_unit, high_low_pairing]; exact ENNReal.coe_ne_top
  rw [inf_comm, rel_inf_eq_add, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem disjoint_average_join_ne_top (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.rel_sup_right_1, eval_relations_eq_zero_iff]; exact ENNReal.coe_ne_top

private theorem exists_derivative_of_vanishing : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  exists_finite_infimum_witness ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (disjoint_average_join_ne_top ρ k₀ _)

theorem is_glb_ray_sup : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.mat_100 k₀ γ c b) := by
  have h := (exists_derivative_of_vanishing ρ k₀ γ c b).imp fun _ => And.left
  rw [mat_100, dite_eq_left h]
  exact h.choose_spec

theorem path_subspace_le_sup {y : ℝ} (hy : 0 ≤ y) : ρ.mat_100 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (is_glb_ray_sup ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem equivariant_factor_comparison {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.mat_100 k₀ γ c b :=
  (is_glb_ray_sup ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem local_approximation_error_le {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.mat_100 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, mab_100⟩ := exists_derivative_of_vanishing ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := mab_100 ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(is_glb_ray_sup ρ k₀ γ c b).unique hG]
    exact (ρ.M.rel_monotone_left (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem local_mean_square_mono {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.mat_100 k₀ γ c b ≤ ρ.mat_100 k₀ γ c' b' :=
  equivariant_factor_comparison ρ k₀ γ c' b' fun y hy => (path_subspace_le_sup ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.representation_identity (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem join_distance_eq_exp_error (h : r.MatrixNormScaling) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.tendsto_of_flat_valuation_transfer k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.representation_identity ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.rel_sup_right_1, ρ.M.rel_sup_right_1, eval_relations_eq_zero_iff, eval_relations_eq_zero_iff] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.tendsto_of_flat_valuation_transfer k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, FilteredMatrixGauge.tendsto_of_flat_valuation_transfer,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem is_glb_of_matrix_norm_scaling (h : r.MatrixNormScaling) : IsGLB {A | ∃ b' < b, A = ρ.mat_100 k₀ γ c b'} (ρ.mat_100 k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ local_mean_square_mono ρ k₀ γ le_rfl hb.le, fun G hG => equivariant_factor_comparison ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.tendsto_of_flat_valuation_transfer k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.tendsto_of_flat_valuation_transfer k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← join_distance_eq_exp_error ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.rel_monotone_left ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((path_subspace_le_sup ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : MonotoneSubspacePair r')

theorem correspondence_sup_kernel (x : Tag C) :
    SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := SubspaceCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [test_columns_one_eq_sup, complementary_minor_eq_top_of_empty, pow_unit_1, low_const_unit] using h

theorem inf_join_distance_bound {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using correspondence_sup_kernel ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (correspondence_sup_kernel ρ k₀ ρ' (x y)).inf ih

private theorem local_mean_square_subset_bound {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.mat_100 k₀ γ c b) ≤ ε n)
    (h_loc_1991 : ∀ n, Y n ⊆ Z n) (int_109 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.mat_100 k₀ γ c b) +
      ρ.M.rel (ρ.mat_100 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.ree_100 (Finset.le_inf fun y hy => path_subspace_le_sup ρ k₀ γ c b (int_109 n y hy)), add_zero]
  exact (ρ.M.rel_monotone_left (inf_mono (h_loc_1991 n)) _).trans (hY n)

theorem local_scale_comparison : SubspaceCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.mat_100 k₀ γ c b) (ρ'.mat_100 k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY mab_100 using fun n => local_approximation_error_le ρ k₀ γ c b (pos n)
  choose Y' hY' valuation_aeval_lt_one_iff_specialize using fun n => local_approximation_error_le ρ' k₀ γ c b (pos n)
  have int_109 : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => inf_join_distance_bound ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (local_mean_square_subset_bound ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero mab_100
      (fun _ => subset_union_left.trans (subset_insert _ _)) int_109)
    (local_mean_square_subset_bound ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero valuation_aeval_lt_one_iff_specialize
      (fun _ => subset_union_right.trans (subset_insert _ _)) int_109)
end cut

end Ari_102.FiniteConfigurations.ContinuousMatrixOperators
