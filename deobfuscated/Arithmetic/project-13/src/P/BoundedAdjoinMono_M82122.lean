import P.BoundedAdjoinMono_M48061
import P.WittEvaluationSubmoduleLaws_M84070

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Fintype (card)
open w_arith.AllDegreesForm_1

namespace PolynomialEvaluation_7

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

theorem boa_100 (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c c' : ℝ} {a : WittVector p S}
    (h : SeparatingFormFamily.bounded_adjoin_representation p K n x c a)
    (hc : c ≤ c') : SeparatingFormFamily.bounded_adjoin_representation p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

theorem bounded_adjoin_representation_mono (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c c' : ℕ} {a : WittVector p S}
    (h : SeparatingFormFamily.bounded_adjoin_representation p K n x c a)
    (hc : c ≤ c') : SeparatingFormFamily.bounded_adjoin_representation p K n x c' a :=
  boa_100 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
theorem bounded_adjoin_zero (c : ℝ) : SeparatingFormFamily.bounded_adjoin_representation p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem witt_map_adjoin_representation (w : WittVector p K) (c : ℕ) :
    SeparatingFormFamily.bounded_adjoin_representation p K n x c (WittVector.map (algebraMap K S) w) := fun j _ => by
  rw [WittVector.map_coeff]
  refine SeparatingFormFamily.witt_evaluation_submodule_mono p K n x ?_ (SeparatingFormFamily.algebra_map_mem_witt_evaluation p K n x _)
  positivity

theorem bounded_adjoin_generator (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (l : η) : SeparatingFormFamily.bounded_adjoin_representation p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

theorem bounded_adjoin_int_cast_1 (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (c : ℕ) (m : ℤ) :
    SeparatingFormFamily.bounded_adjoin_representation p K n x c (m : WittVector p S) :=
  boa_100 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

theorem bounded_adjoin_representation_add (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c : ℕ} {a b : WittVector p S}
    (ha : SeparatingFormFamily.bounded_adjoin_representation p K n x c a)
    (hb : SeparatingFormFamily.bounded_adjoin_representation p K n x c b) : SeparatingFormFamily.bounded_adjoin_representation p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

theorem bounded_adjoin_representation_mul (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c c' : ℕ} {a b : WittVector p S}
    (ha : SeparatingFormFamily.bounded_adjoin_representation p K n x c a)
    (hb : SeparatingFormFamily.bounded_adjoin_representation p K n x c' b) : SeparatingFormFamily.bounded_adjoin_representation p K n x ((c + c' : ℕ) : ℝ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

theorem bounded_adjoin_representation_pow (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c : ℕ} {a : WittVector p S}
    (ha : SeparatingFormFamily.bounded_adjoin_representation p K n x c a) (m : ℕ) :
    SeparatingFormFamily.bounded_adjoin_representation p K n x ((m * c : ℕ) : ℝ) (a ^ m) := by
  induction m with
  | zero => simpa using bounded_adjoin_int_cast_1 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact bounded_adjoin_representation_mul hL ih ha

theorem bounded_adjoin_sum (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, SeparatingFormFamily.bounded_adjoin_representation p K n x c (f i)) : SeparatingFormFamily.bounded_adjoin_representation p K n x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_zero (x := x) (K := K) (n := n) (c : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact bounded_adjoin_representation_add hL (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bounded_adjoin_prod (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {c : ℕ} {α : Type} (s : Finset α) (f : α → WittVector p S)
    (h : ∀ i ∈ s, SeparatingFormFamily.bounded_adjoin_representation p K n x c (f i)) :
        SeparatingFormFamily.bounded_adjoin_representation p K n x ((s.card * c : ℕ) : ℝ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_adjoin_int_cast_1 hL (x := x) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem bounded_adjoin_of_evaluation (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {α : Type} (v : α → WittVector p S) {T g : ℕ}
    (wed_100 : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p K n x T (v i)) (f : MvPolynomial α ℤ) (hf : f.totalDegree ≤ g) :
    SeparatingFormFamily.bounded_adjoin_representation p K n x ((g * T : ℕ) : ℝ) (eval₂Hom (Int.castRingHom (WittVector p S)) v f) := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  refine bounded_adjoin_sum hL _ _ fun d hd => ?_
  have height_bound_prod : ∀ s : Finset α,
      SeparatingFormFamily.bounded_adjoin_representation p K n x (((∑ i ∈ s, d i) * T : ℕ) : ℝ) (∏ i ∈ s, v i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using bounded_adjoin_int_cast_1 hL (x := x) 0 1
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL (bounded_adjoin_representation_pow hL (wed_100 i) (d i)) ih) (le_of_eq (by ring))
  have exists_weighted_homogeneous_monic_relation : (∑ i ∈ d.support, d i) ≤ g := (le_totalDegree hd).trans hf
  refine bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL (bounded_adjoin_int_cast_1 hL 0 (f.coeff d)) (height_bound_prod d.support)) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right T exists_weighted_homogeneous_monic_relation

theorem witt_polynomial_evaluation_bound_1 (hL : SeparatingFormFamily.polynomial_elimination_condition_70) {α β : Type} (c : α → WittVector p S)
    (z : β → WittVector p S) {T g : ℕ}
    (hc : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p K n x T (c i)) (hz : ∀ i, SeparatingFormFamily.bounded_adjoin_representation p K n x T (z i))
    (f : MvPolynomial (α ⊕ β) ℤ) (hf : f.totalDegree ≤ g) :
        SeparatingFormFamily.bounded_adjoin_representation p K n x ((g * T : ℕ) : ℝ) (eval_nested_mv_polynomial c z f) :=
  bounded_adjoin_of_evaluation hL (Sum.elim c z) (fun i => by
      cases i with | inl i => exact hc i | inr i => exact hz i) f hf

omit [Fact p.Prime] [CharP K p] in
theorem witt_coeff_zero_mem (hn : 0 < n) {c : ℕ} {a : WittVector p S} (h : SeparatingFormFamily.bounded_adjoin_representation p K n x c a) :
    a.coeff 0 ∈ SeparatingFormFamily.witt_evaluation_submodule p K n x ((c : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  have h0 := h 0 hn
  rwa [zero_add, pow_one, mul_div_assoc] at h0

omit [CharP K p] in
theorem aeval_mem_of_integral_coeffs {σ : Type} (f : σ → S) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ v, f v ∈ SeparatingFormFamily.witt_evaluation_submodule p K n x q)
    (P : MvPolynomial σ K) {D : ℕ} (hP : P.totalDegree ≤ D) :
        aeval f P ∈ SeparatingFormFamily.witt_evaluation_submodule p K n x (D * q) := by
  refine SeparatingFormFamily.aeval_mem_witt_submodule p K n x f (fun _ => q) hf P fun d hd => ?_
  have h1 : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ D := by exact_mod_cast (le_totalDegree hd).trans hP
  rw [Finsupp.weight_apply]
  calc (d.sum fun _ e => e • q) = ((d.sum fun _ e => e : ℕ) : ℝ) * q := by
        simp [Finsupp.sum, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ D * q := by gcongr

end Laws

theorem coeff_zero_nested_eval {p : ℕ} [Fact p.Prime] {α β R : Type} [CommRing R]
    (c : α → WittVector p R)
    (z : β → WittVector p R) (f : MvPolynomial (α ⊕ β) ℤ) :
    (eval_nested_mv_polynomial c z f).coeff 0 = eval_nested_mv_polynomial (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) f := by
  have h : (WittVector.constantCoeff (p := p) (R := R)).comp (eval_nested_mv_polynomial c z) =
      eval_nested_mv_polynomial (fun i => (c i).coeff 0) (fun i => (z i).coeff 0) :=
    ringHom_ext (fun r => by simp [eval_nested_mv_polynomial]) fun i => by cases i <;> simp [eval_nested_mv_polynomial]
  exact DFunLike.congr_fun h f

theorem exists_iterated_exponential_bound {g n : ℕ} (hn : n ≤ g) :
    1 + n * (1 + (g + (1 + g * g))) ≤ (g + 2) ^ 8 ∧ g * (1 + n * (1 + (g + (1 + g * g)))) ≤
        (g + 2) ^ 8 ∧
      n * (g * (1 + n * (1 + (g + (1 + g * g)))) + (g + 2) ^ 3 * (1 + (1 + g * g))) ≤ (g + 2) ^ 8 ∧
      (g + 2) ^ 3 * (1 + (1 + g * g)) ≤ (g + 2) ^ 8 := by
  set M := g + 2 with hM
  have hM2 : 2 ≤ M := by omega
  have hT : 1 + n * (1 + (g + (1 + g * g))) ≤ M ^ 3 := by
    have h1 : n * (1 + (g + (1 + g * g))) ≤ g * (1 + (g + (1 + g * g))) := Nat.mul_le_mul_right _ hn
    have h2 : M ^ 3 = g * (1 + (g + (1 + g * g))) + 1 + (5 * g * g + 10 * g + 7) := by rw [hM]; ring
    omega
  have hB : 1 + (1 + g * g) ≤ M ^ 2 := by
    have h2 : M ^ 2 = 1 + (1 + g * g) + (4 * g + 2) := by rw [hM]; ring
    omega
  have h_loc_1514 : g * (1 + n * (1 + (g + (1 + g * g)))) ≤ M ^ 4 := by
    calc _ ≤ M * M ^ 3 := Nat.mul_le_mul (by omega) hT
      _ = M ^ 4 := by ring
  have hmono : ∀ a b, a ≤ b → M ^ a ≤ M ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h5 : M ^ 3 * (1 + (1 + g * g)) ≤ M ^ 5 := by
    calc _ ≤ M ^ 3 * M ^ 2 := Nat.mul_le_mul_left _ hB
      _ = M ^ 5 := by ring
  refine ⟨hT.trans (hmono 3 8 (by norm_num)), h_loc_1514.trans (hmono 4 8 (by norm_num)), ?_,
    h5.trans (hmono 5 8 (by norm_num))⟩
  calc _ ≤ M * (M ^ 5 + M ^ 5) := Nat.mul_le_mul (by omega)
        (Nat.add_le_add (h_loc_1514.trans (hmono 4 5 (by norm_num))) h5)
    _ ≤ M * (M * M ^ 5) := Nat.mul_le_mul_left _
        (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hM2)
    _ ≤ M ^ 8 := by rw [← mul_assoc, ← pow_two, ← pow_add]; exact hmono _ _ (by norm_num)

end PolynomialEvaluation_7

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ]

open PolynomialEvaluation_7 in
theorem galois_model_size_bound (hL : SeparatingFormFamily.polynomial_elimination_condition_70) (𝒜 : Int_103 γ ι ζ φ μ κ) (n k g : ℕ) (den cof : μ → _)
    (num : μ → _) (hn : 0 < n) (hP : ∀ j, CompatiblePolynomialPresentation (𝒜.exists_ring_model_of_galois_rat_func j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g) (hsize : 𝒜.Pol_100 g)
    (hb : ∀ j, Bounded_1 g (den j) ∧ Bounded_1 g (cof j) ∧ ∀ l, Bounded_1 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → witt_vector_ring p) (c : γ → witt_vector_ring p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (S : Type) [Field S] [Algebra (padic_matrix_set_transform p) S] [CharP S p]
    (X : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → WittVector p S)
    (E : WittVector p S) (hE : witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) X
        (specialize c' (∏ j, rename (exists_realization_with_prescribed_basis j) (den j))) * E = 1) :
    let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c a)
    let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S := fun o => o.elim E X
    ∃ (t : ι → WittVector p S) (IntegralFieldExtensions_4 u : WittVector p S),
      (∀ l, X (.inl (some l)) = X (.inl none) * t l) ∧ eval_nested_mv_polynomial cS t 𝒜.D * IntegralFieldExtensions_4 = 1 ∧
      u * (WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c' none) * X (.inl none)) ^ g = 1 ∧
      (∀ l, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (t l)) ∧
      SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y (((g + 2) ^ 8 : ℕ) : ℝ) IntegralFieldExtensions_4 ∧
          SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y (((g + 2) ^ 8 : ℕ) : ℝ) u ∧
      SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (eval_nested_mv_polynomial cS t 𝒜.D) ∧
      (∀ j f, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (eval_nested_mv_polynomial cS t (𝒜.β j f))) ∧
      (∀ j f i, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y (((g + 2) ^ 8 : ℕ) : ℝ) (eval_nested_mv_polynomial cS t (𝒜.z j f i))) ∧
      ∀ j f, ∃ v ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y (((g + 2) ^ 8 : ℕ) : ℝ),
        v * (eval_nested_mv_polynomial cS t (𝒜.β j f)).coeff 0 ^ p ^ (n - 1) = 1 := by
  intro cS y
  classical
  have hnle : n ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with h_arg_8980
  have hq : 0 ≤ q := by positivity
  set B : ℕ := 1 + g * g with h_arg_8588
  obtain ⟨h_arg_2283, h_mem_1839⟩ : ∃ f : Option γ → WittVector p S, ∀ o, f o =
      WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c' o) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h_loc_6829, h_loc_10274⟩ : ∃ f : μ → IndependentTriple ι φ → WittVector p S, ∀ j w, f j w =
      X (Sum.map id (fun w => (j, w)) w) :=
    ⟨_, fun _ _ => rfl⟩
  have hx0 : ∀ j, h_loc_6829 j (.inl none) = X (.inl none) := fun j => by rw [h_loc_10274]; rfl
  have hxs : ∀ j l, h_loc_6829 j (.inl (some l)) = X (.inl (some l)) := fun j l => by rw [h_loc_10274]; rfl
  have h_mem_621 : ∀ a, h_arg_2283 (some a) = h_arg_2283 none * cS a := fun a => by rw [h_mem_1839, h_mem_1839, hc a, map_mul]
  have height_bound_prod : (∏ j, eval_nested_mv_polynomial h_arg_2283 (h_loc_6829 j) (den j)) * E = 1 := by
    refine Eq.trans ?_ hE
    rw [w_arith.V.is_adapted_family.witt_discriminant_condition.witt_eval_specialize, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_rename]
    congr 1
    funext a
    rcases a with a | a | a <;> simp [h_mem_1839, h_loc_10274, exists_realization_with_prescribed_basis]
  obtain ⟨h_loc_9946, h_arg_4138⟩ : ∃ f : μ → WittVector p S,
      ∀ j, f j = E * ∏ j' ∈ Finset.univ.erase j, eval_nested_mv_polynomial h_arg_2283 (h_loc_6829 j') (den j') := ⟨_, fun _ => rfl⟩
  have h_loc_1884 : ∀ j, eval_nested_mv_polynomial h_arg_2283 (h_loc_6829 j) (den j) * h_loc_9946 j = 1 := fun j => by
    rw [h_arg_4138]
    refine Eq.trans ?_ height_bound_prod
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    ring
  have hdu : ∀ j, IsUnit (eval_nested_mv_polynomial h_arg_2283 (h_loc_6829 j) (den j)) := fun j => isUnit_of_dvd_one ⟨_, (h_loc_1884 j).symm⟩
  obtain ⟨eventually_eq_of_equal_invariants⟩ := ‹Nonempty μ›
  obtain ⟨hcu, hxu⟩ := ((hP eventually_eq_of_equal_invariants) (WittVector p S) h_arg_2283 (h_loc_6829 eventually_eq_of_equal_invariants)).1 (hdu eventually_eq_of_equal_invariants)
  rw [hx0] at hxu
  obtain ⟨reindex_sigma_of_admissible, hix⟩ := hxu.exists_right_inv
  obtain ⟨t, h_arg_6956⟩ : ∃ f : ι → WittVector p S, ∀ l, f l = X (.inl (some l)) * reindex_sigma_of_admissible :=
      ⟨_, fun _ => rfl⟩
  have ht : ∀ l, X (.inl (some l)) = X (.inl none) * t l := fun l => by
    rw [h_arg_6956, mul_left_comm, hix, mul_one]
  have scaled_root_bound : ∀ (R : Type) [CommRing R] (c : γ → R) (t : ι → R) j,
      eval_polynomial_mv_polynomial c t 0 (𝒜.exists_ring_model_of_galois_rat_func j).W = 0 := by
    intros; simp [Int_103.exists_ring_model_of_galois_rat_func, eval_polynomial_mv_polynomial]
  have h_loc_22160 : ∀ j (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : IndependentTriple ι φ → R)
      (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (eval_nested_mv_polynomial c' x (den j)) → IsUnit (eval_nested_mv_polynomial c t 𝒜.D) ∧ ∀ f,
          IsUnit (eval_nested_mv_polynomial c t (𝒜.β j f)) := by
    intro j R _ c' c x t hc hx h
    have h1 := (((hP j) R c' x).2 c t 0 hc hx (scaled_root_bound R c t j)).1.1 h
    refine ⟨h1.2.2.1, fun f => ?_⟩
    simpa [Int_103.exists_ring_model_of_galois_rat_func, eval_polynomial_mv_polynomial] using h1.2.2.2.1 f
  have hxj : ∀ j l, h_loc_6829 j (.inl (some l)) = h_loc_6829 j (.inl none) * t l := fun j l => by
    rw [hxs, hx0]; exact ht l
  have h_loc_14607 : IsUnit (eval_nested_mv_polynomial cS t 𝒜.D) := (h_loc_22160 eventually_eq_of_equal_invariants _ h_arg_2283 cS (h_loc_6829 eventually_eq_of_equal_invariants) t h_mem_621 (hxj eventually_eq_of_equal_invariants) (hdu eventually_eq_of_equal_invariants)).1
  obtain ⟨IntegralFieldExtensions_4, h_le_1681⟩ := h_loc_14607.exists_right_inv
  have hc0 : (c' none).coeff 0 ≠ 0 := by
    intro h0
    apply (hcu.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
    change (h_arg_2283 none).coeff 0 = 0
    rw [h_mem_1839, WittVector.map_coeff, h0, map_zero]
  obtain ⟨is_integrally_closed_mv_polynomial_fin, hic⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hc0).exists_right_inv
  have h_loc_12272 : h_arg_2283 none * WittVector.map (algebraMap (padic_matrix_set_transform p) S) is_integrally_closed_mv_polynomial_fin = 1 := by
    rw [h_mem_1839, ← map_mul, hic, map_one]
  have h_loc_9068 : ∀ v, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((1 : ℕ) : ℝ) (X v) := fun v => bounded_adjoin_generator hL (some v)
  have h_mem_1776 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((1 : ℕ) : ℝ) E := bounded_adjoin_generator hL none
  have h_loc_442 : ∀ j, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y (B : ℝ) (h_loc_9946 j) := fun j => by
    rw [h_arg_4138]
    have hf : ∀ j' ∈ Finset.univ.erase j,
        SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((g * 1 : ℕ) : ℝ) (eval_nested_mv_polynomial h_arg_2283 (h_loc_6829 j') (den j')) :=
      fun j' _ => witt_polynomial_evaluation_bound_1 hL h_arg_2283 (h_loc_6829 j') (fun o => by rw [h_mem_1839]; exact witt_map_adjoin_representation _ 1)
        (fun w => by rw [h_loc_10274]; exact h_loc_9068 _) (den j') (hb j').1.1
    refine bounded_adjoin_representation_mono hL (bounded_adjoin_representation_mul hL h_mem_1776 (bounded_adjoin_prod hL _ _ hf)) ?_
    have hcard : (Finset.univ.erase j).card ≤ g :=
      Finset.card_erase_le.trans (by rw [Finset.card_univ]; exact hμ)
    rw [mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g hcard) 1
  have key : ∀ j (P : MvPolynomial (γ ⊕ ι) ℤ), Bounded_1 g P →
      (∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : IndependentTriple ι φ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        IsUnit (eval_nested_mv_polynomial c' x (den j)) → IsUnit (eval_nested_mv_polynomial c t P)) →
      reindex_sigma_of_admissible.coeff 0 ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y (((g + B : ℕ) : ℝ) * q) ∧
      ∃ b ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q),
        (eval_nested_mv_polynomial cS t P).coeff 0 * b = 1 := by
    intro j P hPb h_loc_14659
    obtain ⟨v, w, m, wed_100, hw, hm, hS⟩ := bounded_denominator_substitution (den j) P (hb j).1 hPb
      (fun R _ c' x h => (((hP j) R c' x).1 h).2) h_loc_14659 (fun o => (c' o).coeff 0)
          (fun a => (c a).coeff 0)
      (fun a => by rw [hc a]; exact WittVector.mul_coeff_zero _ _)
    obtain ⟨filtration_height_data, hxb⟩ : ∃ f : IndependentTriple ι φ → S, ∀ w, f w = (h_loc_6829 j w).coeff 0 := ⟨_, fun _ => rfl⟩
    have hden : eval_nested_mv_polynomial (fun o => algebraMap (padic_matrix_set_transform p) S ((c' o).coeff 0)) filtration_height_data (den j) *
        (h_loc_9946 j).coeff 0 = 1 := by
      have h1 := congrArg (fun a : WittVector p S => a.coeff 0) (h_loc_1884 j)
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, coeff_zero_nested_eval] at h1
      have h_le_6229 : (fun i => (h_arg_2283 i).coeff 0) = fun o => algebraMap (padic_matrix_set_transform p) S ((c' o).coeff 0) :=
        funext fun o => by rw [h_mem_1839, WittVector.map_coeff]
      have h_loc_7375 : (fun i => (h_loc_6829 j i).coeff 0) = filtration_height_data := funext fun w => (hxb w).symm
      rw [h_le_6229, h_loc_7375] at h1
      exact h1
    obtain ⟨h0, h1⟩ := hS S filtration_height_data ((h_loc_9946 j).coeff 0) hden
    have h_loc_11787 : filtration_height_data (.inl none) * reindex_sigma_of_admissible.coeff 0 = 1 := by
      have h2 := congrArg (fun a : WittVector p S => a.coeff 0) hix
      simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
      rw [hxb, hx0]
      exact h2
    have heq : reindex_sigma_of_admissible.coeff 0 = aeval filtration_height_data v * (h_loc_9946 j).coeff 0 :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h0) (h_loc_11787.trans h0.symm)
    have h_mem_1974 : ∀ w, filtration_height_data w ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y (((1 : ℕ) : ℝ) * q) := fun w => by
      rw [hxb, h_loc_10274]; exact witt_coeff_zero_mem hn (h_loc_9068 _)
    have tangent_size_one_of_height_axioms : 0 ≤ ((1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    have bra_100 : (h_loc_9946 j).coeff 0 ∈ SeparatingFormFamily.witt_evaluation_submodule p (padic_matrix_set_transform p) n y ((B : ℝ) * q) :=
        witt_coeff_zero_mem hn (h_loc_442 j)
    have h_mem_1658 := aeval_mem_of_integral_coeffs filtration_height_data tangent_size_one_of_height_axioms h_mem_1974 v wed_100
    constructor
    · rw [heq]
      refine SeparatingFormFamily.witt_evaluation_submodule_mono p (padic_matrix_set_transform p) n y (le_of_eq ?_)
          (SeparatingFormFamily.mul_mem_witt_evaluation_submodule p (padic_matrix_set_transform p) n y h_mem_1658 bra_100)
      push_cast; ring
    · refine ⟨aeval filtration_height_data w * (h_loc_9946 j).coeff 0 ^ m, ?_, ?_⟩
      · have h_loc_23872 := aeval_mem_of_integral_coeffs filtration_height_data tangent_size_one_of_height_axioms h_mem_1974 w hw
        have hem := SeparatingFormFamily.pow_mem_witt_evaluation_submodule_1 p (padic_matrix_set_transform p) n y bra_100 m
        refine SeparatingFormFamily.witt_evaluation_submodule_mono p (padic_matrix_set_transform p) n y ?_ (SeparatingFormFamily.mul_mem_witt_evaluation_submodule p (padic_matrix_set_transform p) n y h_loc_23872 hem)
        have hm' : (m : ℝ) ≤ ((g + 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hm
        have h_loc_10351 : 0 ≤ (B : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
        have := mul_le_mul_of_nonneg_right hm' h_loc_10351
        push_cast at this ⊢
        nlinarith
      · have exc_101 : (fun l => (t l).coeff 0) = fun l =>
            filtration_height_data (.inl (some l)) * (aeval filtration_height_data v * (h_loc_9946 j).coeff 0) := by
          funext l
          rw [h_arg_6956, WittVector.mul_coeff_zero, heq, hxb, hxs]
        have h_ne_zero_896 : (fun i => (cS i).coeff 0) = fun a => algebraMap (padic_matrix_set_transform p) S ((c a).coeff 0) :=
          funext fun a => WittVector.map_coeff _ _ _
        rw [coeff_zero_nested_eval, exc_101, h_ne_zero_896]
        exact h1
  obtain ⟨h_arg_13923, -⟩ := key eventually_eq_of_equal_invariants 𝒜.D hsize.1 fun R _ c' c x t hc hx h => (h_loc_22160 eventually_eq_of_equal_invariants R c' c x t hc hx h).1
  have h_loc_4428 : SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((n * (1 + (g + B)) : ℕ) : ℝ) reindex_sigma_of_admissible :=
    bounded_witt_adjoin_stability hL y (c := 1) (c₀ := g + B) (h_loc_9068 (.inl none))
        (by rw [mul_div_assoc]; exact h_arg_13923) hix
  have htS : ∀ l, SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((1 + n * (1 + (g + B)) : ℕ) : ℝ) (t l) := fun l => by
    rw [h_arg_6956]; exact bounded_adjoin_representation_mul hL (h_loc_9068 _) h_loc_4428
  have h_ne_126 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, P.totalDegree ≤ g →
      SeparatingFormFamily.bounded_adjoin_representation p (padic_matrix_set_transform p) n y ((g * (1 + n * (1 + (g + B))) : ℕ) : ℝ) (eval_nested_mv_polynomial cS t P) :=
          fun P hP =>
    witt_polynomial_evaluation_bound_1 hL cS t (fun a => witt_map_adjoin_representation (c a) _) htS P hP
  obtain ⟨-, hecke_transform, h_loc_15673, h_arg_3190⟩ := key eventually_eq_of_equal_invariants 𝒜.D hsize.1 fun R _ c' c x t hc hx h =>
      (h_loc_22160 eventually_eq_of_equal_invariants R c' c x t hc hx h).1
  have h_loc_15474 : IntegralFieldExtensions_4.coeff 0 = hecke_transform := by
    have h2 := congrArg (fun a : WittVector p S => a.coeff 0) h_le_1681
    simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h_arg_3190) (h2.trans h_arg_3190.symm)
  have h_loc_13481 := bounded_witt_adjoin_stability hL y (c := g * (1 + n * (1 + (g + B))))
      (c₀ := (g + 2) ^ 3 * (1 + B))
    (h_ne_126 𝒜.D hsize.1.1) (by rw [mul_div_assoc, h_loc_15474]; exact h_loc_15673) h_le_1681
  have h_cont_24 := exists_iterated_exponential_bound hnle
  have hpq : (p : ℝ) ^ (n - 1) * q = 1 := by
    rw [h_arg_8980, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ⟨t, IntegralFieldExtensions_4, (WittVector.map (algebraMap (padic_matrix_set_transform p) S) is_integrally_closed_mv_polynomial_fin * reindex_sigma_of_admissible) ^ g, ht, h_le_1681, ?_, fun l => ?_,
      ?_, ?_, ?_,
    fun j f => ?_, fun j f i => ?_, fun j f => ?_⟩
  · have h3 : WittVector.map (algebraMap (padic_matrix_set_transform p) S) is_integrally_closed_mv_polynomial_fin * reindex_sigma_of_admissible * (h_arg_2283 none * X (.inl none)) = 1 := by
      rw [show WittVector.map (algebraMap (padic_matrix_set_transform p) S) is_integrally_closed_mv_polynomial_fin * reindex_sigma_of_admissible * (h_arg_2283 none * X (.inl none)) =
        (h_arg_2283 none * WittVector.map (algebraMap (padic_matrix_set_transform p) S) is_integrally_closed_mv_polynomial_fin) * (X (.inl none) * reindex_sigma_of_admissible) by
          ring, h_loc_12272, hix, one_mul]
    rw [← mul_pow, ← h_mem_1839, h3, one_pow]
  · exact bounded_adjoin_representation_mono hL (htS l) h_cont_24.1
  · exact bounded_adjoin_representation_mono hL h_loc_13481 h_cont_24.2.2.1
  · refine bounded_adjoin_representation_mono hL (bounded_adjoin_representation_pow hL (bounded_adjoin_representation_mul hL (witt_map_adjoin_representation is_integrally_closed_mv_polynomial_fin 0) h_loc_4428) g) ?_
    rw [zero_add]
    exact (Nat.mul_le_mul_left g (Nat.le_add_left _ 1)).trans h_cont_24.2.1
  · exact bounded_adjoin_representation_mono hL (h_ne_126 𝒜.D hsize.1.1) h_cont_24.2.1
  · exact bounded_adjoin_representation_mono hL (h_ne_126 _ (hsize.2.2.1 j f).1) h_cont_24.2.1
  · exact bounded_adjoin_representation_mono hL (h_ne_126 _ (hsize.2.1 j f i).1) h_cont_24.2.1
  · obtain ⟨-, b, h_le_3715, hb1⟩ := key j (𝒜.β j f) (hsize.2.2.1 j f)
      fun R _ c' c x t hc hx h => (h_loc_22160 j R c' c x t hc hx h).2 f
    refine ⟨b ^ p ^ (n - 1), ?_, by rw [← mul_pow, mul_comm, hb1, one_pow]⟩
    refine SeparatingFormFamily.witt_evaluation_submodule_mono p (padic_matrix_set_transform p) n y ?_ (SeparatingFormFamily.pow_mem_witt_evaluation_submodule_1 p (padic_matrix_set_transform p) n y h_le_3715 (p ^ (n - 1)))
    calc (((p ^ (n - 1) : ℕ) : ℝ) * ((((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * q))
        = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) * ((p : ℝ) ^ (n - 1) * q) := by push_cast; ring
      _ = (((g + 2) ^ 3 * (1 + B) : ℕ) : ℝ) := by rw [hpq, mul_one]
      _ ≤ (((g + 2) ^ 8 : ℕ) : ℝ) := Nat.cast_le.2 h_cont_24.2.2.2

end w_arith.FixedDegree_1
