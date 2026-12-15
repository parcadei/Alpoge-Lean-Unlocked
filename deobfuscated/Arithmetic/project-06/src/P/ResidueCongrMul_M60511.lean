module
public import P.AffineRatioCover_M31523

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix w_arith.V.weighted_order_bound
open Fintype (card)

section pointed_polynomial_specialization_condition
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem val_eq_hom (y : z.A) : z.val y = z.φ y := by simp [FieldValuedPoint.val, y.2]

private theorem has_value_at_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  have h := val_eq_hom z (⟨a, ha⟩ + ⟨b, hb⟩)
  rw [map_add] at h
  exact h.trans (congrArg₂ _ (val_eq_hom z ⟨a, ha⟩).symm (val_eq_hom z ⟨b, hb⟩).symm)

private theorem residue_congr_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have h := val_eq_hom z (⟨a, ha⟩ * ⟨b, hb⟩)
  rw [map_mul] at h
  exact h.trans (congrArg₂ _ (val_eq_hom z ⟨a, ha⟩).symm (val_eq_hom z ⟨b, hb⟩).symm)

private theorem val_int_cast (n : ℤ) : z.val (n : K) = n := by
  have h := val_eq_hom z (n : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem place_val_zero : z.val (0 : K) = 0 := by
  simpa using val_int_cast z 0

private theorem place_val_linear_combination {α : Type} (s : Finset α) (a : α → K) (h : ∀ x, a x ∈ z.A) :
    z.val (∑ x ∈ s, a x) = ∑ x ∈ s, z.val (a x) := by
  classical
  refine Finset.induction_on s (by simpa using place_val_zero z) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.sum_insert hx, has_value_at_add z (h x) (sum_mem fun y _ => h y), ih]

end pointed_polynomial_specialization_condition

private theorem rat_cast_mem_valuation_subring (𝒢 : Germ ℚ) (r : ℚ) : (r : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (r : 𝒢.K) = r := by
  have hden : ((r.den : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have h_loc_15804 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) = r.den := by simpa using val_int_cast 𝒢.z r.den
  have has_matrix_derivative_at_ratio : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hinv := 𝒢.isLocal _ hden (by rw [h_loc_15804]; exact has_matrix_derivative_at_ratio)
  have hnum : ((r.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
  have hr : (r : 𝒢.K) = (r.num : 𝒢.K) * ((r.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  have hv1 : 𝒢.z.val ((r.den : ℤ) : 𝒢.K) * 𝒢.z.val (((r.den : ℤ) : 𝒢.K)⁻¹) = 1 := by
    rw [← residue_congr_mul 𝒢.z hden hinv, mul_inv_cancel₀ (by exact_mod_cast r.den_nz)]
    simpa using val_int_cast 𝒢.z (K := 𝒢.K) 1
  rw [h_loc_15804] at hv1
  refine ⟨hr ▸ mul_mem hnum hinv, ?_⟩
  rw [hr, residue_congr_mul 𝒢.z hnum hinv, val_int_cast, eq_inv_of_mul_eq_one_right hv1]
  rw [← div_eq_mul_inv]
  exact Rat.num_div_den r

section polynomial_direction_condition_1
variable {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K)

private def rational_coordinate_span (n : ℕ) : Submodule ℚ (ν → K) :=
  Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length ≤ n ∧ x = iterated_derivation v ℓ ∘ Ψ}

private theorem iterated_derivation_cons_apply (i : κ) (ℓ : List κ) (g : K) :
    iterated_derivation v (i :: ℓ) g = v i (iterated_derivation v ℓ g) := rfl

private theorem sum_smul_derivation_apply_1 [Fintype κ] (c : κ → ℚ) (y : K) :
    (∑ a, (c a : K) • v a) y = ∑ a, (c a : K) * v a y := by
  simp [Derivation.smul_apply]

private theorem derivation_mem_succ [Fintype κ] {n : ℕ} (d : Derivation ℚ K K) (c : κ → ℚ)
    (hd : ∀ y, d y = ∑ a, (c a : K) * v a y) {g : ν → K} (hg : g ∈ rational_coordinate_span v Ψ n) :
    ⇑d ∘ g ∈ rational_coordinate_span v Ψ (n + 1) := by
  have key : rational_coordinate_span v Ψ n ≤ (rational_coordinate_span v Ψ (n + 1)).comap (d.toLinearMap.compLeft ν) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ℓ, hℓ, rfl⟩
    have h : d.toLinearMap.compLeft ν (iterated_derivation v ℓ ∘ Ψ) =
        ∑ a, c a • (iterated_derivation v (a :: ℓ) ∘ Ψ) := by
      funext l
      change d (iterated_derivation v ℓ (Ψ l)) = _
      rw [hd]
      simp [Finset.sum_apply, Rat.smul_def, iterated_derivation_cons_apply]
    simp only [SetLike.mem_coe, Submodule.mem_comap, h]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a :: ℓ, by simp; omega, rfl⟩)
  exact key hg

private theorem mem_filtration_of_mem_derivation_span {n N : ℕ} (h : n < N) {g : ν → K} (hg : g ∈ rational_coordinate_span v Ψ n) :
    g ∈ factorial_bound_absorption v Ψ N := by
  have key : rational_coordinate_span v Ψ n ≤ (factorial_bound_absorption v Ψ N).restrictScalars ℚ := Submodule.span_le.mpr (by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact Submodule.subset_span ⟨ℓ, by omega, rfl⟩)
  exact key hg

private theorem iterated_linear_combination_mem_span [Fintype κ] (E : Matrix κ κ ℚ) (ℓ : List κ) :
    iterated_derivation (fun i => ∑ b, (E i b : K) • v b) ℓ ∘ Ψ ∈ rational_coordinate_span v Ψ ℓ.length := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], le_rfl, rfl⟩
  | cons i ℓ ih => exact derivation_mem_succ v Ψ _ (E i) (sum_smul_derivation_apply_1 v (E i)) ih

end polynomial_direction_condition_1

section LocalSectionAxioms
variable (𝒢 : Germ ℚ) {κ ν : Type} [Fintype ν] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)

omit [Fintype ν] in
private theorem mem_ring_and_relation_space {j n : ℕ}
    (hA : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, iterated_derivation v ℓ (Ψ l) ∈ 𝒢.z.A) (hn : n ≤ j)
    {g : ν → 𝒢.K} (hg : g ∈ rational_coordinate_span v Ψ n) :
    (∀ l, g l ∈ 𝒢.z.A) ∧ ∀ N, n < N → 𝒢.z.val ∘ g ∈ 𝒢.rational_relation_space v Ψ N := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ℓ, hℓ, rfl⟩ := hx
    exact ⟨fun l => hA ℓ (hℓ.trans hn) l, fun N hN => Submodule.subset_span ⟨ℓ, by omega, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, fun N _ => ?_⟩
    have h0 : 𝒢.z.val ∘ (0 : ν → 𝒢.K) = 0 := funext fun _ => place_val_zero 𝒢.z
    rw [h0]
    exact zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (x + y) = 𝒢.z.val ∘ x + 𝒢.z.val ∘ y :=
      funext fun l => has_value_at_add 𝒢.z (hx.1 l) (hy.1 l)
    rw [h]
    exact add_mem (hx.2 N hN) (hy.2 N hN)
  | smul r x _ hx =>
    have hr := rat_cast_mem_valuation_subring 𝒢 r
    have hm : ∀ l, (r • x) l = (r : 𝒢.K) * x l := fun l => by simp [Rat.smul_def]
    refine ⟨fun l => by rw [hm]; exact mul_mem hr.1 (hx.1 l), fun N hN => ?_⟩
    have h : 𝒢.z.val ∘ (r • x) = r • (𝒢.z.val ∘ x) := funext fun l => by
      rw [Function.comp_apply, hm, residue_congr_mul 𝒢.z hr.1 (hx.1 l), hr.2]
      simp
    rw [h]
    exact Submodule.smul_mem _ r (hx.2 N hN)

private theorem rational_relation_matrix_bound {N m : ℕ} (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ)
    (d : Derivation ℚ 𝒢.K 𝒢.K)
    (hQ : ∀ x ∈ factorial_bound_absorption v Ψ N, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b)
    (hb : ∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.rational_relation_space v Ψ N)
    (h_loc_5200 : ∀ i l, b i l ∈ 𝒢.z.A) (h_mem_2433 : ∀ i l, d (b i l) ∈ 𝒢.z.A)
    {g : ν → 𝒢.K} (hg : g ∈ factorial_bound_absorption v Ψ N) (hgA : ∀ l, g l ∈ 𝒢.z.A) (h_arg_14122 : ∀ l, d (g l) ∈ 𝒢.z.A) :
    𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) ∈ 𝒢.rational_relation_space v Ψ N := by
  obtain ⟨y, hy⟩ : ∃ y : Fin m → 𝒢.K, y = fun i => ∑ l, g l * (Q l i : 𝒢.K) := ⟨_, rfl⟩
  have h_le_4957 : ∀ l i, ((Q l i : ℤ) : 𝒢.K) ∈ 𝒢.z.A := fun _ _ => intCast_mem _ _
  have hyA : ∀ i, y i ∈ 𝒢.z.A := fun i => by
    rw [hy]
    exact sum_mem fun l _ => mul_mem (hgA l) (h_le_4957 l i)
  have hdy : ∀ i, d (y i) = ∑ l, (Q l i : 𝒢.K) * d (g l) := fun i => by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, zero_add, smul_eq_mul]
  have h_mem_303 : ∀ i, d (y i) ∈ 𝒢.z.A := fun i => by
    rw [hdy]
    exact sum_mem fun l _ => mul_mem (h_le_4957 l i) (h_arg_14122 l)
  have hvy : ∀ i, 𝒢.z.val (y i) = ((𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ)) i := fun i => by
    rw [hy, place_val_linear_combination 𝒢.z _ _ fun l => mul_mem (hgA l) (h_le_4957 l i)]
    simp only [vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [residue_congr_mul 𝒢.z (hgA l) (h_le_4957 l i), val_int_cast]
  have hgl : ∀ l, g l = ∑ i, y i * b i l := fun l => by
    have h := congrFun (hQ g hg) l
    rw [hy]
    simpa [vecMul, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  have h_loc_5629 : ∀ i l, y i * b i l ∈ 𝒢.z.A := fun i l => mul_mem (hyA i) (h_loc_5200 i l)
  have h_mem_1114 : ∀ i l, y i * d (b i l) + b i l * d (y i) ∈ 𝒢.z.A := fun i l =>
    add_mem (mul_mem (hyA i) (h_mem_2433 i l)) (mul_mem (h_loc_5200 i l) (h_mem_303 i))
  have h_loc_1927 : ∀ l, 𝒢.z.val (d (g l)) =
      ∑ i, (𝒢.z.val (y i) * 𝒢.z.val (d (b i l)) + 𝒢.z.val (b i l) * 𝒢.z.val (d (y i))) :=
        fun l => by
    have h : d (g l) = ∑ i, (y i * d (b i l) + b i l * d (y i)) := by
      conv_lhs => rw [hgl l]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h, place_val_linear_combination 𝒢.z _ _ fun i => h_mem_1114 i l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [has_value_at_add 𝒢.z (mul_mem (hyA i) (h_mem_2433 i l)) (mul_mem (h_loc_5200 i l) (h_mem_303 i)),
      residue_congr_mul 𝒢.z (hyA i) (h_mem_2433 i l), residue_congr_mul 𝒢.z (h_loc_5200 i l) (h_mem_303 i)]
  have heq : 𝒢.z.val ∘ (⇑d ∘ g) - (𝒢.z.val ∘ g) ᵥ*
      (Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i l => 𝒢.z.val (d (b i l))) =
      ∑ i, 𝒢.z.val (d (y i)) • (𝒢.z.val ∘ b i) := by
    have hv' : (𝒢.z.val ∘ g) ᵥ* Q.map ((↑) : ℤ → ℚ) = fun i => 𝒢.z.val (y i) :=
      funext fun i => (hvy i).symm
    funext l
    rw [← vecMul_vecMul, hv']
    simp only [Pi.sub_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h_loc_1927 l]
    simp only [vecMul, dotProduct, Matrix.of_apply]
    rw [Finset.sum_add_distrib, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hb i)

end LocalSectionAxioms

private theorem padic_norm_sum_le {q : ℕ} [Fact q.Prime] {α : Type} (s : Finset α) (F : α → ℚ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ a ∈ s, (padicNorm q (F a) : ℝ) ≤ B) :
    (padicNorm q (∑ a ∈ s, F a) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc (padicNorm q (F a + ∑ x ∈ s, F x) : ℝ)
        ≤ max (padicNorm q (F a) : ℝ) (padicNorm q (∑ x ∈ s, F x) : ℝ) := by
          exact_mod_cast padicNorm.nonarchimedean
      _ ≤ B := max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem local_derivation_relation_estimate (h_le_872 : graded_expansion_absolute_value_independence) (𝒢 : Germ ℚ) (j : ℕ) {ι κ ν : Type}
    [Finite ι] [Fintype κ] [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ)
    (hf : ∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A)
    (hΨ : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, iterated_derivation v ℓ (Ψ l) ∈ 𝒢.z.A)
    (hch : ∀ i ≤ j, 𝒢.placewise_integral_shift_decomposition f v Ψ i) (hε : 0 ≤ ε)
    (hE : ∀ i, filtered_witt_bound w ε (𝒢.z.val ∘ f) ((E * 𝒢.exists_complementary_rank_minor v f) i))
    (hM : ∀ l, rational_place_norm w (𝒢.z.val (Ψ l)) ≤ M) (ℓ : List κ) (hℓ : ℓ.length ≤ j) :
    ∃ x : ν → ℚ,
      x - 𝒢.z.val ∘ iterated_derivation (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.rational_relation_space v Ψ ℓ.length ∧
        ∀ l, rational_place_norm w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length := by
  classical
  have := Fintype.ofFinite ι
  set e : κ → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, (E i b : 𝒢.K) • v b with he
  induction ℓ with
  | nil =>
    refine ⟨𝒢.z.val ∘ Ψ, ?_, fun l => by simpa using hM l⟩
    have h0 : 𝒢.z.val ∘ Ψ - 𝒢.z.val ∘ iterated_derivation e [] ∘ Ψ = 0 := sub_self _
    rw [h0]
    exact zero_mem _
  | cons i galois_coordinate_eq ih =>
    have hn : galois_coordinate_eq.length + 1 ≤ j := by simpa using hℓ
    obtain ⟨x', h_loc_19810, h_mem_1533⟩ := ih (by omega)
    obtain ⟨m, b, Q, hm, hQ, hb, hbf, h_loc_3705⟩ := hch (galois_coordinate_eq.length + 1) hn w
    choose k c h_cont_126 using hbf
    have hd : ∀ y, e i y = ∑ a, (E i a : 𝒢.K) * v a y := sum_smul_derivation_apply_1 v (E i)
    have h_loc_3933 : ∀ i' l, b i' l = f (k i' l) - c i' l := fun i' l => by
      rw [← (h_cont_126 i' l).1]; ring
    have h_loc_5200 : ∀ i' l, b i' l ∈ 𝒢.z.A := fun i' l => by
      rw [h_loc_3933]; exact sub_mem (hf _).1 (intCast_mem _ _)
    have h_mem_754 : ∀ k', e i (f k') ∈ 𝒢.z.A := fun k' => by
      rw [hd]; exact sum_mem fun a _ => mul_mem (rat_cast_mem_valuation_subring 𝒢 _).1 ((hf k').2.2 a)
    have hdb : ∀ i' l, e i (b i' l) = e i (f (k i' l)) := fun i' l => by
      rw [h_loc_3933, map_sub, Derivation.map_intCast, sub_zero]
    have h_mem_2433 : ∀ i' l, e i (b i' l) ∈ 𝒢.z.A := fun i' l => by rw [hdb]; exact h_mem_754 _
    have h_loc_20924 : ∀ k', 𝒢.z.val (e i (f k')) = (E * 𝒢.exists_complementary_rank_minor v f) i k' := fun k' => by
      rw [hd, place_val_linear_combination 𝒢.z _ _ fun a => mul_mem (rat_cast_mem_valuation_subring 𝒢 _).1 ((hf k').2.2 a),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [residue_congr_mul 𝒢.z (rat_cast_mem_valuation_subring 𝒢 _).1 ((hf k').2.2 a), (rat_cast_mem_valuation_subring 𝒢 _).2]
      rfl
    have h_loc_7275 : ∀ i' l, 𝒢.z.val (e i (b i' l)) = (E * 𝒢.exists_complementary_rank_minor v f) i (k i' l) := fun i' l => by
      rw [hdb, h_loc_20924]
    set P : Matrix ν ν ℚ := Q.map ((↑) : ℤ → ℚ) * Matrix.of fun i' l => 𝒢.z.val (e i (b i' l))
      with hP
    have key : ∀ n, n ≤ galois_coordinate_eq.length → ∀ g ∈ rational_coordinate_span v Ψ n,
        𝒢.z.val ∘ (⇑(e i) ∘ g) - (𝒢.z.val ∘ g) ᵥ* P ∈ 𝒢.rational_relation_space v Ψ (galois_coordinate_eq.length + 1) ∧
          𝒢.z.val ∘ (⇑(e i) ∘ g) ∈ 𝒢.rational_relation_space v Ψ (n + 2) := by
      intro n hnl g hg
      have con_105 := derivation_mem_succ v Ψ (e i) (E i) hd hg
      have h_loc_6259 := mem_ring_and_relation_space 𝒢 v Ψ hΨ (by omega) hg
      have h_loc_22624 := mem_ring_and_relation_space 𝒢 v Ψ hΨ (by omega) con_105
      exact ⟨rational_relation_matrix_bound 𝒢 v Ψ (N := galois_coordinate_eq.length + 1) b Q (e i) hQ hb h_loc_5200 h_mem_2433
        (mem_filtration_of_mem_derivation_span v Ψ (by omega) hg) h_loc_6259.1 h_loc_22624.1, h_loc_22624.2 (n + 2) (by omega)⟩
    have is_unit_of_matrix_base_change : 𝒢.rational_relation_space v Ψ galois_coordinate_eq.length ≤
        (𝒢.rational_relation_space v Ψ (galois_coordinate_eq.length + 1)).comap (Matrix.vecMulLinear P) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h_arg_14497, h_arg_10684, rfl⟩
      have hk := key h_arg_14497.length (by omega) _ (Submodule.subset_span ⟨h_arg_14497, le_rfl, rfl⟩)
      simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.vecMulLinear_apply]
      rw [← sub_sub_cancel (𝒢.z.val ∘ (⇑(e i) ∘ (iterated_derivation v h_arg_14497 ∘ Ψ)))
        ((𝒢.z.val ∘ (iterated_derivation v h_arg_14497 ∘ Ψ)) ᵥ* P)]
      exact sub_mem (Submodule.span_mono (by
        rintro _ ⟨h_loc_1138, h_ne_zero_938, rfl⟩; exact ⟨h_loc_1138, by omega, rfl⟩) hk.2) hk.1
    have hY := iterated_linear_combination_mem_span v Ψ E galois_coordinate_eq
    have h_loc_23163 := (key galois_coordinate_eq.length le_rfl _ hY).1
    refine ⟨x' ᵥ* P, ?_, ?_⟩
    · have hsplit : x' ᵥ* P - 𝒢.z.val ∘ iterated_derivation e (i :: galois_coordinate_eq) ∘ Ψ =
          (x' - 𝒢.z.val ∘ iterated_derivation e galois_coordinate_eq ∘ Ψ) ᵥ* P -
            (𝒢.z.val ∘ (⇑(e i) ∘ (iterated_derivation e galois_coordinate_eq ∘ Ψ)) - (𝒢.z.val ∘ iterated_derivation e galois_coordinate_eq ∘ Ψ) ᵥ* P) := by
        rw [Matrix.sub_vecMul]
        have : 𝒢.z.val ∘ iterated_derivation e (i :: galois_coordinate_eq) ∘ Ψ = 𝒢.z.val ∘ (⇑(e i) ∘ (iterated_derivation e galois_coordinate_eq ∘ Ψ)) := rfl
        rw [this]
        abel
      rw [hsplit, List.length_cons]
      exact sub_mem (is_unit_of_matrix_base_change h_loc_19810) h_loc_23163
    · intro l
      have hxl : (x' ᵥ* P) l =
          ∑ i', (∑ l', x' l' * (Q l' i' : ℚ)) * (E * 𝒢.exists_complementary_rank_minor v f) i (k i' l) := by
        rw [hP, ← vecMul_vecMul]
        simp only [vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, h_loc_7275]
      have hball := fun i' => ((h_le_872 ι (𝒢.z.val ∘ f) (fun k' => (hf k').2.1)).2 w ε _).1 (hE i)
        (k i' l) |>.1 (h_cont_126 i' l).2
      rw [hxl, List.length_cons]
      rcases w with _ | q
      ·
        simp only [rational_place_norm, Option.elim] at h_mem_1533 hball ⊢
        set B := M * ((card ν : ℝ) * ε) ^ galois_coordinate_eq.length with hB
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (h_mem_1533 l)
        have h_loc_18213 : ∀ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| ≤ B := fun i' => by
          have hQi : ∑ l', |((Q l' i' : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h_loc_3705 rfl i'
          push_cast
          calc |∑ l', (x' l' : ℝ) * ((Q l' i' : ℤ) : ℝ)|
              ≤ ∑ l', |(x' l' : ℝ)| * |((Q l' i' : ℤ) : ℝ)| := by
                simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun l' => (x' l' : ℝ) *
                  ((Q l' i' : ℤ) : ℝ)) Finset.univ
            _ ≤ ∑ l', B * |((Q l' i' : ℤ) : ℝ)| :=
                Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_right (h_mem_1533 l') (abs_nonneg _)
            _ = B * ∑ l', |((Q l' i' : ℤ) : ℝ)| := (Finset.mul_sum _ _ _).symm
            _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQi hB0
            _ = B := mul_one B
        rw [Rat.cast_sum]
        simp only [Rat.cast_mul]
        calc |∑ i', ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.exists_complementary_rank_minor v f) i (k i' l) : ℝ)|
            ≤ ∑ i', |((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ)| *
                |((E * 𝒢.exists_complementary_rank_minor v f) i (k i' l) : ℝ)| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i' =>
                ((∑ l', x' l' * (Q l' i' : ℚ) : ℚ) : ℝ) * ((E * 𝒢.exists_complementary_rank_minor v f) i (k i' l) : ℝ))
                Finset.univ
          _ ≤ ∑ _i' : Fin m, B * ε :=
              Finset.sum_le_sum fun i' _ => mul_le_mul (h_loc_18213 i') (hball i') (abs_nonneg _) hB0
          _ = m * (B * ε) := by simp
          _ ≤ card ν * (B * ε) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hB0 hε)
          _ = M * ((card ν : ℝ) * ε) ^ (galois_coordinate_eq.length + 1) := by rw [hB]; ring
      ·
        have : Fact (q : ℕ).Prime := ⟨q.2⟩
        simp only [rational_place_norm, Option.elim, one_pow, mul_one] at h_mem_1533 hball ⊢
        have first_period_eq : 0 ≤ M := le_trans (by exact_mod_cast padicNorm.nonneg _) (h_mem_1533 l)
        refine padic_norm_sum_le _ _ first_period_eq fun i' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        refine le_trans (mul_le_mul ?_ (hball i') (by exact_mod_cast padicNorm.nonneg _) first_period_eq)
          (mul_one M).le
        refine padic_norm_sum_le _ _ first_period_eq fun l' _ => ?_
        rw [padicNorm.mul, Rat.cast_mul]
        calc ((padicNorm q (x' l') : ℚ) : ℝ) * ((padicNorm q (Q l' i' : ℚ) : ℚ) : ℝ) ≤ M * 1 :=
              mul_le_mul (h_mem_1533 l') (by exact_mod_cast padicNorm.of_int _)
                (by exact_mod_cast padicNorm.nonneg _) first_period_eq
          _ = M := mul_one M

public theorem matrix_prime_independence : prime_span_of_absolute_value_independence := by
  intro _ h_le_872 𝒢 j ι κ ν _ _ _ _ f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ
  exact local_derivation_relation_estimate h_le_872 𝒢 j f v Ψ E w ε M hf hΨ hch hε hE hM ℓ hℓ

end w_arith.V.number_field_polynomial_2
