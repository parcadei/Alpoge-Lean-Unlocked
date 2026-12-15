import Mathlib
import P.LatticeEmbeddingProductBound_M30228
import P.ExistsLatticeLimit_M61628
import P.PowPreservesCoordinatePair_M03726
import P.AdicArithmeticAction_M52450
import P.LatticeEmbeddingTraceBound_M83779
import P.AdicLatticeFiltrationEstimate_M10402
import P.NormEqProdCyclicAction_M04454

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem lattice_mul_shift_bound (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ exists_kernel_vector_or_bounded_multiplier K M v α i → y ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      x * y ∈ exists_kernel_vector_or_bounded_multiplier K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      arithmeticAction_1 K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j ∧
          isi_100 K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      isi_100 K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * arithmeticAction_1 K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ exists_kernel_vector_or_bounded_multiplier K M v α k → w - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j →
      z * w ∈ exists_kernel_vector_or_bounded_multiplier K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (lattice_norm_antitone α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, com_102⟩ : ∃ f : Additive (adic_unit_subgroup K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : adic_unit_subgroup K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [com_102, com_102] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have log_height_add_le_of_finrank_le : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [com_102, com_102, com_102]; rfl
  have house_zero_2 : val 0 = 1 := by rw [com_102]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← log_height_add_le_of_finrank_le, neg_add_cancel, house_zero_2]
  have h_mem_434 : ∀ x, val x - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j := by
    intro x; rw [com_102]; exact (lattice_embedding_product_bound α hα c hmul j hj _).1 (Additive.toMul x).2
  have uniform_intermediate_valuation_condition_1 : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using lattice_filtration_convergence α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (lattice_embedding_product_bound α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [com_102]; exact IsUnit.unit_spec hu
  choose T hT using fun x => uniform_intermediate_valuation_condition_1 (arithmeticAction_1 K M (v.adicCompletion K) σ (val x)) (by
    rw [show arithmeticAction_1 K M (v.adicCompletion K) σ (val x) - 1 = arithmeticAction_1 K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact arithmetic_action_mem_lattice α σ j _ (h_mem_434 x))
  let S : AddMonoid.End (Additive (adic_unit_subgroup K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, house_zero_2, map_one])
      map_add' := fun x y => hinj (by rw [hT, log_height_add_le_of_finrank_le, log_height_add_le_of_finrank_le, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = arithmeticAction_1 K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = arithmeticAction_1 K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, one_matrix_action]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', matrix_mul_action_eq_comp_apply, ← ih, ← hS]
      rfl
  have h_loc_4948 : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, arithmeticAction_1 K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact house_zero_2
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← log_height_add_le_of_finrank_le]
      rfl
  have hN : ∀ x, val (FiniteGroupCounting_1.endomorphism_power S (orderOf σ) x) = isi_100 K M (v.adicCompletion K) (val x) := by
    intro x
    rw [norm_eq_prod_cyclic_action σ hσ, ← h_loc_4948]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = arithmeticAction_1 K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨prepend_coordinate_pair, h_loc_16121⟩ : ∃ prepend_coordinate_pair : ℕ → AddSubgroup (Additive (adic_unit_subgroup K M v α j)),
      ∀ r x, x ∈ prepend_coordinate_pair r ↔ val x - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r) := ha
          have hb' : val b - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r) := hb
          show val (a + b) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [log_height_add_le_of_finrank_le]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (h_mem_434 b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r)
          rw [house_zero_2, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r) := ha
          show val (-a) - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (h_mem_434 (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have ten_101 : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, one_matrix_action]
    rfl
  have hanti : ∀ r, prepend_coordinate_pair (r + 1) ≤ prepend_coordinate_pair r := by
    intro r x hx
    rw [h_loc_16121] at hx ⊢
    exact lattice_norm_antitone α (by push_cast; omega) hx
  have htop : prepend_coordinate_pair 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [h_loc_16121]; simpa using h_mem_434 x
  have h_loc_23633 : ∀ r x, x ∈ prepend_coordinate_pair r → S x ∈ prepend_coordinate_pair r := by
    intro r x hx
    rw [h_loc_16121] at hx ⊢
    rw [hS1]; exact arithmetic_action_mem_lattice α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ prepend_coordinate_pair r) → x = 0 := by
    intro x hx
    apply hinj
    rw [house_zero_2]
    refine sub_eq_zero.1 (eq_zero_of_mem_all_adic_lattices α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (h_loc_16121 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact lattice_norm_antitone α hk this
    · have := (h_loc_16121 (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (adic_unit_subgroup K M v α j), (∀ r, y r ∈ prepend_coordinate_pair r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ prepend_coordinate_pair r := by
    intro y hy
    obtain ⟨s, hs⟩ := exists_lattice_limit α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, log_height_add_le_of_finrank_le]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((h_loc_16121 r _).1 (hy r)) (h_mem_434 _))
    have hs0 : s - 1 ∈ exists_kernel_vector_or_bounded_multiplier K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, house_zero_2] using this
    obtain ⟨variable_degree_and_coeff_le, hsx⟩ := uniform_intermediate_valuation_condition_1 s hs0
    refine ⟨variable_degree_and_coeff_le, fun r => ?_⟩
    rw [h_loc_16121, sub_eq_add_neg variable_degree_and_coeff_le, log_height_add_le_of_finrank_le, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (h_mem_434 _)
  have h_loc_22845 : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have symmetric_shear_conjugation : ∀ r x, x ∈ prepend_coordinate_pair r → S x - x ∈ prepend_coordinate_pair (r + 1) →
      ∃ y ∈ prepend_coordinate_pair r, x - FiniteGroupCounting_1.endomorphism_power S (orderOf σ) y ∈ prepend_coordinate_pair (r + 1) := by
    intro r x hx h_loc_12867
    rw [h_loc_16121] at hx h_loc_12867
    rw [hcast] at h_loc_12867
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : arithmeticAction_1 K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), log_height_add_le_of_finrank_le, hS] at h_loc_12867
      have h1 : arithmeticAction_1 K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (arithmeticAction_1 K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(arithmeticAction_1 K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ h_loc_12867 (h_mem_434 x)
    obtain ⟨b, hb, hab⟩ := adic_arithmetic_action α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ exists_kernel_vector_or_bounded_multiplier K M v α j := lattice_norm_antitone α (by omega) hb
    obtain ⟨y, hy⟩ := uniform_intermediate_valuation_condition_1 (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [h_loc_16121, hy]; simpa using hb
    · rw [h_loc_16121, hcast, sub_eq_add_neg x, log_height_add_le_of_finrank_le]
      have hq' := hneg (FiniteGroupCounting_1.endomorphism_power S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := adic_lattice_filtration_estimate α c hmul (j + r) hi b hb
      have h1 : val x * val (-FiniteGroupCounting_1.endomorphism_power S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ b) -
            (isi_100 K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ b))) *
            val (-FiniteGroupCounting_1.endomorphism_power S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (h_mem_434 _)
  have g1 : ∀ r x, x ∈ prepend_coordinate_pair r → FiniteGroupCounting_1.endomorphism_power S (orderOf σ) x ∈ prepend_coordinate_pair (r + 1) →
      ∃ y ∈ prepend_coordinate_pair r, x - (y - S y) ∈ prepend_coordinate_pair (r + 1) := by
    intro r x hx h_le_3333
    rw [h_loc_16121] at hx h_le_3333
    rw [hcast, hN] at h_le_3333
    have hi : (c : ℤ) < j + r := by omega
    have hc := adic_lattice_filtration_estimate α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have trace_bound_of_entry_bounds : ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ (val x - 1) ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ (val x - 1) = (isi_100 K M (v.adicCompletion K) (val x) - 1) -
          (isi_100 K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), arithmeticAction_1 K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem h_le_3333 hc
    obtain ⟨b, hb, hab⟩ := lattice_embedding_trace_bound α hα σ hσ (j + r) (val x - 1) hx trace_bound_of_entry_bounds
    have hbj : b ∈ exists_kernel_vector_or_bounded_multiplier K M v α j := lattice_norm_antitone α (by omega) hb
    obtain ⟨y, hy⟩ := uniform_intermediate_valuation_condition_1 (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [h_loc_16121, hy]; simpa using hb
    · rw [h_loc_16121, hcast, show x - (y - S y) = x + S y + -y by abel, log_height_add_le_of_finrank_le, log_height_add_le_of_finrank_le, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have h_loc_9138 : arithmeticAction_1 K M (v.adicCompletion K) σ b ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r) := arithmetic_action_mem_lattice α σ _ _ hb
      have height_bound_prod : (val x - 1) * arithmeticAction_1 K M (v.adicCompletion K) σ b ∈ exists_kernel_vector_or_bounded_multiplier K M v α (j + r + 1) :=
        lattice_norm_antitone α (by omega) (hmul _ _ _ _ hx h_loc_9138)
      have h1 : val x * arithmeticAction_1 K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - arithmeticAction_1 K M (v.adicCompletion K) σ b)) + (val x - 1) * arithmeticAction_1 K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab height_bound_prod) (h_mem_434 _)
  have hH := endomorphism_filtration_bound S (orderOf σ) ten_101 prepend_coordinate_pair hanti htop h_loc_23633 hsep hcomp symmetric_shear_conjugation g1
  have algebraic_of_unique_normalization : ∀ x, S x = x → ∃ y, FiniteGroupCounting_1.endomorphism_power S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [h_loc_22845, hx, sub_self]
    have hsub : Subsingleton (FiniteGroupCounting_1.integral_differential_tensor_lattice S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (FiniteGroupCounting_1.endomorphism_power S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have exists_root_action_scalar : ∀ x, FiniteGroupCounting_1.endomorphism_power S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (FiniteGroupCounting_1.endomorphism_power S (orderOf σ)).ker := by
      show FiniteGroupCounting_1.endomorphism_power S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (FiniteGroupCounting_1.iterate_fixed_points S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (FiniteGroupCounting_1.endomorphism_power S (orderOf σ)).ker) :
        (FiniteGroupCounting_1.endomorphism_power S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (FiniteGroupCounting_1.endomorphism_power S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← h_loc_22845]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu h_loc_6445 => ?_⟩
  · obtain ⟨x, hx⟩ := uniform_intermediate_valuation_condition_1 u hu
    obtain ⟨y, hy⟩ := algebraic_of_unique_normalization x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : adic_unit_subgroup K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← com_102]; exact h_mem_434 y, ?_⟩
    rw [← com_102, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := uniform_intermediate_valuation_condition_1 u hu
    obtain ⟨y, hy⟩ := exists_root_action_scalar x (hinj (by rw [hN, hx, house_zero_2]; exact h_loc_6445))
    refine ⟨((Additive.toMul y : adic_unit_subgroup K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← com_102]; exact h_mem_434 y, ?_⟩
    rw [← com_102, ← hx, ← hS, ← log_height_add_le_of_finrank_le, ← hy, sub_add_cancel]


end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
