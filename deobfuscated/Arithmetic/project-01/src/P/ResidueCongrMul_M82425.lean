module
public import P.AffineRatioCover_M31523

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

section Calculus
variable {K κ ν : Type} [Field K] [CharZero K]

private theorem derivation_sum_apply_1 {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ K K) (y : K) :
    (∑ i ∈ s, D i) y = ∑ i ∈ s, D i y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

private theorem iterated_derivation_cons_apply (v : κ → Derivation ℚ K K) (a : κ) (ℓ : List κ) (g : K) :
    iterated_derivation v (a :: ℓ) g = v a (iterated_derivation v ℓ g) := rfl

private theorem iterated_derivation_perm_1 (v : κ → Derivation ℚ K K) (wed_100 : ∀ a b g, v a (v b g) = v b (v a g))
    {ℓ galois_coordinate_eq : List κ} (h : ℓ.Perm galois_coordinate_eq) (g : K) : iterated_derivation v ℓ g = iterated_derivation v galois_coordinate_eq g := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [iterated_derivation_cons_apply, iterated_derivation_cons_apply, ih]
  | swap a b ℓ => exact wed_100 b a _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem commute_of_linear_combination_derivations [Fintype κ] (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ)
    (hu : ∀ i, u i = ∑ b, F i b • w b) (hw : ∀ i k, ⁅w i, w k⁆ = 0) (a b : κ) (g : K) :
    u a (u b g) = u b (u a g) := by
  have hc : ∀ i k y, w i (w k y) = w k (w i y) := fun i k y => by
    have h := congrArg (fun D : Derivation ℚ K K => D y) (hw i k)
    simp only [Derivation.commutator_apply] at h
    exact sub_eq_zero.mp h
  simp only [hu, derivation_sum_apply_1, Derivation.smul_apply, map_sum, Derivation.map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [hc, mul_comm]

private theorem iterated_derivation_span_same_length [Fintype κ] (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ)
    (hu : ∀ i, u i = ∑ b, F i b • w b) (Ψ : ν → K) (ℓ : List κ) :
    iterated_derivation u ℓ ∘ Ψ ∈
      Submodule.span ℚ {y | ∃ galois_coordinate_eq : List κ, galois_coordinate_eq.length = ℓ.length ∧ y = iterated_derivation w galois_coordinate_eq ∘ Ψ} := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | cons a ℓ ih =>
    let L : (ν → K) →ₗ[ℚ] (ν → K) := LinearMap.compLeft (u a).toLinearMap ν
    have hL : ∀ (y : ν → K) (l : ν), L y l = u a (y l) := fun y l => rfl
    have key : Submodule.span ℚ {y | ∃ galois_coordinate_eq : List κ, galois_coordinate_eq.length = ℓ.length ∧ y = iterated_derivation w galois_coordinate_eq ∘ Ψ} ≤
        (Submodule.span ℚ {y | ∃ galois_coordinate_eq : List κ, galois_coordinate_eq.length = (a :: ℓ).length ∧
          y = iterated_derivation w galois_coordinate_eq ∘ Ψ}).comap L := by
      rw [Submodule.span_le]
      rintro _ ⟨galois_coordinate_eq, h_le_4752, rfl⟩
      have hsum : L (iterated_derivation w galois_coordinate_eq ∘ Ψ) = ∑ b, F a b • (iterated_derivation w (b :: galois_coordinate_eq) ∘ Ψ) := by
        funext l
        simp only [hL, hu, derivation_sum_apply_1, Derivation.smul_apply, Finset.sum_apply, Pi.smul_apply,
          Function.comp_apply, iterated_derivation_cons_apply]
      rw [SetLike.mem_coe, Submodule.mem_comap, hsum]
      exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b :: galois_coordinate_eq, by simp [h_le_4752], rfl⟩)
    exact key ih

end Calculus

section Values
variable {K ν : Type} [Field K] (z : FieldValuedPoint K ℚ)

private theorem val_eq_hom_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z (add_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_add]
  rfl

private theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z (mul_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_mul]
  rfl

private theorem rat_cast_mem_and_val_1 [CharZero K] (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) (q : ℚ) :
    (q : K) ∈ z.A ∧ z.val (q : K) = q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem _ _
  have h_diff_31 : z.val ((q.den : ℕ) : K) = q.den := by
    rw [val_eq_hom_of_mem z hd]
    have : (⟨((q.den : ℕ) : K), hd⟩ : z.A) = ((q.den : ℕ) : z.A) := rfl
    rw [this, map_natCast]
  have hinv : ((q.den : ℕ) : K)⁻¹ ∈ z.A := hz _ hd (by rw [h_diff_31]; exact_mod_cast q.den_ne_zero)
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem _ _
  have hq : (q : K) = (q.num : K) * ((q.den : ℕ) : K)⁻¹ := by rw [Rat.cast_def, div_eq_mul_inv]
  have hmem : (q : K) ∈ z.A := hq ▸ mul_mem hn hinv
  refine ⟨hmem, ?_⟩
  have hnum : z.val ((q.num : ℤ) : K) = q.num := by
    rw [val_eq_hom_of_mem z hn]
    have : (⟨((q.num : ℤ) : K), hn⟩ : z.A) = ((q.num : ℤ) : z.A) := rfl
    rw [this, map_intCast]
  have height_bound_prod : (q : K) * ((q.den : ℕ) : K) = ((q.num : ℤ) : K) := by
    exact_mod_cast Rat.mul_den_eq_num q
  have h := residue_congr_mul z hmem hd
  rw [height_bound_prod, hnum, h_diff_31] at h
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [eq_div_iff hden |>.mpr h.symm, Rat.num_div_den]

private theorem specialization_mem_span [CharZero K] (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z) (S : Set (ν → K))
    (hS : ∀ y ∈ S, ∀ l, y l ∈ z.A)
    {y : ν → K} (hy : y ∈ Submodule.span ℚ S) :
    (∀ l, y l ∈ z.A) ∧ z.val ∘ y ∈ Submodule.span ℚ ((fun x => z.val ∘ x) '' S) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨hS x hx, Submodule.subset_span ⟨x, hx, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, ?_⟩
    convert Submodule.zero_mem _ using 1
    funext l
    simp only [Function.comp_apply, Pi.zero_apply]
    rw [val_eq_hom_of_mem z (zero_mem _)]
    exact map_zero z.φ
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), ?_⟩
    convert Submodule.add_mem _ hx.2 hy.2 using 1
    funext l
    simp only [Function.comp_apply, Pi.add_apply]
    exact has_value_at_add z (hx.1 l) (hy.1 l)
  | smul q x _ hx =>
    obtain ⟨hq, h_le_85⟩ := rat_cast_mem_and_val_1 z hz q
    refine ⟨fun l => ?_, ?_⟩
    · rw [Pi.smul_apply, Rat.smul_def]
      exact mul_mem hq (hx.1 l)
    · convert Submodule.smul_mem _ q hx.2 using 1
      funext l
      simp only [Function.comp_apply, Pi.smul_apply, Rat.smul_def, smul_eq_mul]
      rw [residue_congr_mul z hq (hx.1 l), h_le_85]

private theorem vanishing_of_change_basis {κ : Type} [CharZero K] [Fintype κ] (hz : w_arith.V.EffectiveHeightBounds.ChartedDeformationData z)
    (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ) (hu : ∀ i, u i = ∑ b, F i b • w b) (Ψ : ν → K)
    (k : ℕ)
    (hA : ∀ ℓ : List κ, ℓ.length < k → ∀ l, iterated_derivation w ℓ (Ψ l) ∈ z.A) :
    (∀ ℓ : List κ, ℓ.length < k → ∀ l, iterated_derivation u ℓ (Ψ l) ∈ z.A) ∧
      Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = z.val ∘ iterated_derivation u ℓ ∘ Ψ} ≤
        Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = z.val ∘ iterated_derivation w ℓ ∘ Ψ} := by
  have hS : ∀ y ∈ {y | ∃ galois_coordinate_eq : List κ, galois_coordinate_eq.length < k ∧ y = iterated_derivation w galois_coordinate_eq ∘ Ψ}, ∀ l, y l ∈ z.A := by
    rintro _ ⟨galois_coordinate_eq, h_le_4752, rfl⟩ l
    exact hA galois_coordinate_eq h_le_4752 l
  have hmem : ∀ ℓ : List κ, ℓ.length < k →
      iterated_derivation u ℓ ∘ Ψ ∈
        Submodule.span ℚ {y | ∃ galois_coordinate_eq : List κ, galois_coordinate_eq.length < k ∧ y = iterated_derivation w galois_coordinate_eq ∘ Ψ} :=
    fun ℓ hℓ => Submodule.span_mono (fun y hy => by
      obtain ⟨galois_coordinate_eq, h, hy⟩ := hy
      exact ⟨galois_coordinate_eq, h ▸ hℓ, hy⟩) (iterated_derivation_span_same_length u w F hu Ψ ℓ)
  refine ⟨fun ℓ hℓ l => (specialization_mem_span z hz _ hS (hmem ℓ hℓ)).1 l, ?_⟩
  rw [Submodule.span_le]
  rintro _ ⟨ℓ, hℓ, rfl⟩
  refine Submodule.span_mono ?_ (specialization_mem_span z hz _ hS (hmem ℓ hℓ)).2
  rintro _ ⟨y, ⟨galois_coordinate_eq, h_le_4752, rfl⟩, rfl⟩
  exact ⟨galois_coordinate_eq, h_le_4752, rfl⟩

end Values

private theorem sum_lengths_lower_bound {κ : Type} [Fintype κ] {m : ℕ} (t : Fin m → List κ)
    (ht : ∀ i k, (t i).Perm (t k) → i = k) (j₀ : ℕ) :
    (m - j₀ ^ card κ) * j₀ ≤ ∑ i, (t i).length := by
  classical
  have hS : (Finset.univ.filter fun i => (t i).length < j₀).card ≤ j₀ ^ card κ := by
    have hcard : (Fintype.piFinset fun _ : κ => Finset.range j₀).card = j₀ ^ card κ := by simp
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun i c => (t i).count c) ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun c => Finset.mem_range.2 (List.count_le_length.trans_lt hi')
    · intro i _ k _ hik
      exact ht i k (List.perm_iff_count.2 fun c => congrFun hik c)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => (t i).length < j₀)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have h1 : (Finset.univ.filter fun i => ¬ (t i).length < j₀).card • j₀ ≤
      ∑ i ∈ Finset.univ.filter (fun i => ¬ (t i).length < j₀), (t i).length :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (t i).length < j₀), (t i).length ≤
      ∑ i, (t i).length :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  rw [smul_eq_mul] at h1
  calc (m - j₀ ^ card κ) * j₀ ≤ (Finset.univ.filter fun i => ¬ (t i).length < j₀).card * j₀ :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := h1.trans h2

theorem submodule_prime_independence : prime_generation_condition := by
  intro h_mem_1663 h_le_5627 𝒢 j ι κ ν _ _ _ _ f v Ψ ε hf hΨ hC hε hcomm hψ hSB
  obtain ⟨E, hE, hball⟩ := hSB
  obtain ⟨complex_auxiliary_function_1, h_loc_117⟩ : ∃ complex_auxiliary_function_1 : κ → Derivation ℚ 𝒢.K 𝒢.K, ∀ i, complex_auxiliary_function_1 i = ∑ b, E i b • v b :=
    ⟨_, fun _ => rfl⟩
  have hcast : (fun i => ∑ b, (E i b : 𝒢.K) • v b) = complex_auxiliary_function_1 := by
    funext i
    rw [h_loc_117]
    refine Finset.sum_congr rfl fun b _ => ?_
    ext y
    simp [Derivation.smul_apply, Rat.smul_def]
  have hinv : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.2 hE)
  have h_le_3177 : ∀ b, v b = ∑ i, E⁻¹ b i • complex_auxiliary_function_1 i := by
    intro b
    simp only [h_loc_117, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hinv, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hS : ∀ k ≤ j + 1, 𝒢.rational_relation_space v Ψ k =
      Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = 𝒢.z.val ∘ iterated_derivation complex_auxiliary_function_1 ℓ ∘ Ψ} := by
    intro k hk
    have h_loc_2316 : ∀ ℓ : List κ, ℓ.length < k → ∀ l, iterated_derivation v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ h l => hΨ ℓ (by omega) l
    have h1 := vanishing_of_change_basis 𝒢.z 𝒢.isLocal complex_auxiliary_function_1 v E h_loc_117 Ψ k h_loc_2316
    have h2 := (vanishing_of_change_basis 𝒢.z 𝒢.isLocal v complex_auxiliary_function_1 E⁻¹ h_le_3177 Ψ k h1.1).2
    exact le_antisymm h2 h1.2
  have h_loc_2541 : ∀ k, (fun ℓ : List κ => 𝒢.z.val ∘ iterated_derivation complex_auxiliary_function_1 ℓ ∘ Ψ) '' {t' | t'.length < k} =
      {y | ∃ ℓ : List κ, ℓ.length < k ∧ y = 𝒢.z.val ∘ iterated_derivation complex_auxiliary_function_1 ℓ ∘ Ψ} := by
    intro k
    ext y
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, rfl⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, rfl⟩
  have hν : 0 < card ν := by
    rcases isEmpty_or_nonempty ν with h | h
    · exact absurd (funext fun l => isEmptyElim l) hψ
    · exact Fintype.card_pos
  have hδ : (0 : ℝ) < card ν * ε := mul_pos (by exact_mod_cast hν) hε
  obtain ⟨m, t, -, hli, hlo_136, stable_subspace_of_commuting_span⟩ := h_le_5627 ν (List κ) (fun ℓ => 𝒢.z.val ∘ iterated_derivation complex_auxiliary_function_1 ℓ ∘ Ψ)
    List.length (j + 1) (𝒢.z.val ∘ Ψ) (card ν * ε) hψ hδ (fun w M hM ℓ hℓ => by
      obtain ⟨y, hy, hyb⟩ := h_mem_1663 𝒢 j ι κ ν f v Ψ E w ε M hf hΨ hC hε.le (hball w) hM ℓ (by omega)
      rw [hcast, hS _ (by omega), ← h_loc_2541] at hy
      exact ⟨y, hy, hyb⟩)
  have h_loc_12334 : Submodule.span ℚ (Set.range ((fun ℓ => 𝒢.z.val ∘ iterated_derivation complex_auxiliary_function_1 ℓ ∘ Ψ) ∘ t)) =
      𝒢.rational_relation_space v Ψ (j + 1) := by
    rw [hlo_136, h_loc_2541, hS _ le_rfl]
  have hm : Module.finrank ℚ (𝒢.rational_relation_space v Ψ (j + 1)) = m := by
    rw [← h_loc_12334, finrank_span_eq_card hli, Fintype.card_fin]
  have h_loc_2421 : ∀ a b g, complex_auxiliary_function_1 a (complex_auxiliary_function_1 b g) = complex_auxiliary_function_1 b (complex_auxiliary_function_1 a g) := commute_of_linear_combination_derivations complex_auxiliary_function_1 v E h_loc_117 hcomm
  have ht : ∀ i k, (t i).Perm (t k) → i = k := by
    intro i k hik
    refine hli.injective ?_
    funext l
    simp only [Function.comp_apply]
    rw [iterated_derivation_perm_1 complex_auxiliary_function_1 h_loc_2421 hik]
  dsimp only
  rw [hm]
  exact ⟨∑ i, (t i).length, sum_lengths_lower_bound t ht, m,
    Matrix.of ((fun ℓ => 𝒢.z.val ∘ iterated_derivation complex_auxiliary_function_1 ℓ ∘ Ψ) ∘ t), hli, h_loc_12334, stable_subspace_of_commuting_span⟩

end w_arith.V.number_field_polynomial_2
