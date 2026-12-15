module
public import P.MvPolynomialReductionCondition_M00728
import P.IteratedDerivationEqHeadTail_M33498
import P.ResidueCongrMul_M76217

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent)
open w_arith.V.weighted_order_bound.MatrixImplicationChain.monomial_coefficient_condition (iterated_derivation_eq_head_tail empty_derivation_word derivation_comp_smul coefficient_linear_map_1
  expand_product_linear_combinations sum_comp_linear_map)
open w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation (has_value_at_add residue_congr_mul place_val_linear_combination has_value_at_prod place_val_zero val_flip_signs)

section Expansion
variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (F : Set K)

private def splitting_properties_of_sharp_mordell_condition (k : ℕ) : Set K :=
  {y | ∃ n ≤ k, ∃ a : Fin n → Fin r, ∃ f ∈ F, y = exists_eventual_affine_exponent (v ∘ a) f}

private def indexed_subring (k : ℕ) : Subring K := Subring.closure (splitting_properties_of_sharp_mordell_condition v F k)

private def linear_endomorphism_subgroup (m : ℕ) : AddSubgroup (K →ₗ[ℚ] K) :=
  AddSubgroup.closure
    {φ | ∃ n < m, ∃ a : Fin n → Fin r, ∃ κ ∈ indexed_subring v F (m - n), φ = κ • exists_eventual_affine_exponent (v ∘ a)}

private theorem iterated_derivation_fin_cons (b : Fin r) {n : ℕ} (a : Fin n → Fin r) :
    exists_eventual_affine_exponent (v ∘ (Fin.cons b a : Fin (n + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ exists_eventual_affine_exponent (v ∘ a) := by
  rw [iterated_derivation_eq_head_tail]
  simp [Function.comp_def]

private theorem finite_bound_mono {k l : ℕ} (h : k ≤ l) : indexed_subring v F k ≤ indexed_subring v F l :=
  Subring.closure_mono fun _ ⟨n, hn, a, f, hf, hy⟩ => ⟨n, hn.trans h, a, f, hf, hy⟩

private theorem mem_zero_stage {f : K} (hf : f ∈ F) : f ∈ indexed_subring v F 0 :=
  Subring.subset_closure ⟨0, le_rfl, Fin.elim0, f, hf, by rw [empty_derivation_word]; rfl⟩

private theorem apply_mem_succ_closure (b : Fin r) {k : ℕ} {y : K} (hy : y ∈ indexed_subring v F k) :
    v b y ∈ indexed_subring v F (k + 1) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, f, hf, rfl⟩ := hx
    refine Subring.subset_closure ⟨n + 1, by omega, Fin.cons b a, f, hf, ?_⟩
    rw [iterated_derivation_fin_cons]
    rfl
  | zero => simp
  | one => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (finite_bound_mono v F k.le_succ hx') hy)
      (mul_mem (finite_bound_mono v F k.le_succ hy') hx)

private theorem linear_combination_comp_mem_succ (c : Fin r → K) (hc : ∀ b, c b ∈ indexed_subring v F 0) {m : ℕ}
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ linear_endomorphism_subgroup v F m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ linear_endomorphism_subgroup v F (m + 1) := by
  induction hφ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hx
    rw [Derivation.coe_sum_linearMap, sum_comp_linear_map]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp, derivation_comp_smul, smul_add,
      smul_smul, smul_smul, ← iterated_derivation_fin_cons]
    refine add_mem (AddSubgroup.subset_closure ⟨n, by omega, a, _, ?_, rfl⟩)
      (AddSubgroup.subset_closure ⟨n + 1, by omega, Fin.cons b a, _, ?_, rfl⟩)
    · refine mul_mem (finite_bound_mono v F (Nat.zero_le _) (hc b)) ?_
      rw [show m + 1 - n = m - n + 1 by omega]
      exact apply_mem_succ_closure v F b hκ
    · refine mul_mem (finite_bound_mono v F (Nat.zero_le _) (hc b)) ?_
      rwa [show m + 1 - (n + 1) = m - n by omega]
  | zero =>
    rw [LinearMap.comp_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [LinearMap.comp_neg]
    exact neg_mem hx

private theorem commutator_mul_mem_lower_order {h : K} (hh : h ∈ F) : ∀ (m : ℕ) (c : Fin m → Fin r → K),
    (∀ j b, c j b ∈ F) →
    (exists_eventual_affine_exponent fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • coefficient_linear_map_1 v c ∈
      linear_endomorphism_subgroup v F m
  | 0, c, _ => by
    convert (linear_endomorphism_subgroup v F 0).zero_mem
    ext x
    simp [coefficient_linear_map_1, empty_derivation_word]
  | m + 1, c, hc => by
    have h1 := linear_combination_comp_mem_succ v F (c 0) (fun b => mem_zero_stage v F (hc 0 b))
      (commutator_mul_mem_lower_order hh m (fun j => c j.succ) fun j b => hc _ _)
    rw [LinearMap.comp_sub, expand_product_linear_combinations] at h1
    have h2 : (∑ b, ∑ a : Fin m → Fin r,
        (c 0 b * v b (h * ∏ j, c j.succ (a j))) • (exists_eventual_affine_exponent (v ∘ a) : K →ₗ[ℚ] K)) ∈
          linear_endomorphism_subgroup v F (m + 1) := by
      refine AddSubgroup.sum_mem _ fun b _ => AddSubgroup.sum_mem _ fun a _ =>
        AddSubgroup.subset_closure ⟨m, m.lt_succ_self, a, _, ?_, rfl⟩
      rw [show m + 1 - m = 0 + 1 by omega]
      refine mul_mem (finite_bound_mono v F (Nat.zero_le _) (mem_zero_stage v F (hc 0 b)))
        (apply_mem_succ_closure v F b (mul_mem (mem_zero_stage v F hh) ?_))
      exact prod_mem fun j _ => mem_zero_stage v F (hc _ _)
    have hw : (exists_eventual_affine_exponent fun j : Fin (m + 1) => ∑ b, c j b • v b) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ
          exists_eventual_affine_exponent fun j : Fin m => ∑ b, c j.succ b • v b :=
      iterated_derivation_eq_head_tail _
    rw [hw, LinearMap.comp_assoc]
    convert add_mem h1 h2 using 1
    abel

private theorem operator_product_eq_sum {m : ℕ} (c : Fin m → Fin r → K) (x : K) :
    coefficient_linear_map_1 v c x = ∑ a : Fin m → Fin r, (∏ j, c j (a j)) * exists_eventual_affine_exponent (v ∘ a) x := by
  rw [coefficient_linear_map_1, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

private theorem residue_derivation_sum_vanishes {τ : Type} [Fintype τ] (z : FieldValuedPoint K ℚ) {m : ℕ} (x : τ → K)
    (y : τ → ℚ)
    (hS : indexed_subring v F m ≤ z.A) (hx : ∀ n < m, ∀ (a : Fin n → Fin r) l, exists_eventual_affine_exponent (v ∘ a) (x l) ∈ z.A)
    (hy : ∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (exists_eventual_affine_exponent (v ∘ a) (x l)) = 0)
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ linear_endomorphism_subgroup v F m) :
    (∀ l, φ (x l) ∈ z.A) ∧ ∑ l, y l * z.val (φ (x l)) = 0 := by
  induction hφ using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hφ
    have hκ' : κ ∈ z.A := hS (finite_bound_mono v F (Nat.sub_le m n) hκ)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun l => mul_mem hκ' (hx n hn a l), ?_⟩
    simp_rw [residue_congr_mul z hκ' (hx n hn a _)]
    rw [show ∑ l, y l * (z.val κ * z.val (exists_eventual_affine_exponent (v ∘ a) (x l))) =
        z.val κ * ∑ l, y l * z.val (exists_eventual_affine_exponent (v ∘ a) (x l)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring, hy n hn a, mul_zero]
  | zero => simp [place_val_zero]
  | add φ ψ _ _ hφ hψ =>
    simp only [LinearMap.add_apply]
    refine ⟨fun l => add_mem (hφ.1 l) (hψ.1 l), ?_⟩
    simp_rw [has_value_at_add z (hφ.1 _) (hψ.1 _), mul_add]
    rw [Finset.sum_add_distrib, hφ.2, hψ.2, add_zero]
  | neg φ _ hφ =>
    simp only [LinearMap.neg_apply]
    refine ⟨fun l => neg_mem (hφ.1 l), ?_⟩
    simp_rw [val_flip_signs z (hφ.1 _), mul_neg]
    rw [Finset.sum_neg_distrib, hφ.2, neg_zero]

end Expansion

theorem polynomial_relation_condition_holds_6 : polynomial_relation_condition_3 := by
  intro K τ _ _ _ z r m v c h x y hA hy
  classical
  set F : Set K := insert h (Set.range fun p : Fin m × Fin r => c p.1 p.2)
  have hF : ∀ f ∈ F, ∀ n ≤ m, ∀ a : Fin n → Fin r, exists_eventual_affine_exponent (v ∘ a) f ∈ z.A := by
    rintro f (rfl | ⟨⟨j, b⟩, rfl⟩) n hn a
    · exact (hA n hn a).1
    · exact (hA n hn a).2.1 j b
  have hS : indexed_subring v F m ≤ z.A := by
    refine (Subring.closure_le).2 ?_
    rintro _ ⟨n, hn, a, f, hf, rfl⟩
    exact hF f hf n hn a
  have h_mem_698 : ∀ f ∈ F, f ∈ z.A := fun f hf => by
    simpa [empty_derivation_word] using hF f hf 0 (Nat.zero_le m) Fin.elim0
  have hxA : ∀ n ≤ m, ∀ (a : Fin n → Fin r) l, exists_eventual_affine_exponent (v ∘ a) (x l) ∈ z.A :=
    fun n hn a => (hA n hn a).2.2
  have hei_109 := residue_derivation_sum_vanishes v F z x y hS (fun n hn => hxA n hn.le) hy
    (commutator_mul_mem_lower_order v F (Set.mem_insert h _) m c fun j b => Or.inr ⟨(j, b), rfl⟩)
  have weighted_polynomial_element_1 : h ∈ z.A := h_mem_698 h (Set.mem_insert h _)
  have h_loc_24499 : ∀ j b, c j b ∈ z.A := fun j b => h_mem_698 _ (Or.inr ⟨(j, b), rfl⟩)
  have h_loc_6093 : ∀ a : Fin m → Fin r, ∏ j, c j (a j) ∈ z.A := fun a => prod_mem fun j _ => h_loc_24499 _ _
  have h_loc_14464 : ∀ l, coefficient_linear_map_1 v c (x l) ∈ z.A := fun l => by
    rw [operator_product_eq_sum]
    exact sum_mem fun a _ => mul_mem (h_loc_6093 a) (hxA m le_rfl a l)
  have h_loc_2390 : ∀ l, z.val (coefficient_linear_map_1 v c (x l)) =
      ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * z.val (exists_eventual_affine_exponent (v ∘ a) (x l)) := fun l => by
    rw [operator_product_eq_sum]
    rw [place_val_linear_combination z _ _ fun a _ => mul_mem (h_loc_6093 a) (hxA m le_rfl a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [residue_congr_mul z (h_loc_6093 a) (hxA m le_rfl a l), has_value_at_prod z _ _ fun j _ => h_loc_24499 _ _]
  have hsplit : ∀ l, (exists_eventual_affine_exponent fun j => ∑ b, c j b • v b) (h * x l) =
      ((exists_eventual_affine_exponent fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • coefficient_linear_map_1 v c) (x l) +
        h * coefficient_linear_map_1 v c (x l) := fun l => by
    simp
  calc ∑ l, y l * z.val ((exists_eventual_affine_exponent fun j => ∑ b, c j b • v b) (h * x l))
      = ∑ l, y l * z.val (((exists_eventual_affine_exponent fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h -
          h • coefficient_linear_map_1 v c) (x l)) + ∑ l, y l * (z.val h * z.val (coefficient_linear_map_1 v c (x l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsplit l, has_value_at_add z (hei_109.1 l) (mul_mem weighted_polynomial_element_1 (h_loc_14464 l)), residue_congr_mul z weighted_polynomial_element_1 (h_loc_14464 l), mul_add]
    _ = z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) *
          ∑ l, y l * z.val (exists_eventual_affine_exponent (v ∘ a) (x l)) := by
        rw [hei_109.2, zero_add]
        simp_rw [h_loc_2390, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        ring

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
