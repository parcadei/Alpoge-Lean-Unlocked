module
public import P.AbsoluteValueExtensionLaws_M72557
import P.Jump_M35996
import P.AlgOfSizeMono_M11521

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.local_height_condition_28
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety
open MvPolynomial

def reconstruction_field (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : FinitelyIndexedField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

def shift {P : Pair} {s : ℕ} (t : Fin s → P.K) (I : Fin P.n → Fin s) (S : Finset (Fin P.n)) : Fin P.n → P.K :=
  fun i => if i ∈ S then 1 + t (I i) else t (I i)

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (1 : K) := by
  classical
  have eva_108 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right eva_108.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair eva_108, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem height_index_condition_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : height_index_condition g P T) : height_index_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => alg_of_size_mono h (hP.2.2.1 b),
    fun j => ⟨(hP.2.2.2 j).1.trans h, (hP.2.2.2 j).2.trans (Nat.pow_le_pow_right two_pos h)⟩⟩

theorem large_degree_power_bounds {G G' : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {s : ℕ} {t : Fin s → P.K} {b : P.K}
    (hG : Lift G G') (hS : Pol_100.EquivariantRadialContraction G) (hP : height_index_condition g P T) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) (hs : s ≤ g)
    (ht : ∀ j, Alg_102 g (P.x ∘ T) (t j)) (hb : Alg_102 g (P.x ∘ T) b) :
    (reconstruction_field P T hP.2.1).Inv_100 (G^[3] g) t ∧
      (reconstruction_field P T hP.2.1).Inv_100 (G^[3] g) (fun I : Fin P.n → Fin s => b * exists_section_derivative_matrix P.aev_100 (t ∘ I)) ∧
      G (G^[3] g) + (P.n + 1) * g ≤ G' g ∧ Alg_102 (G' g) (P.x ∘ T) b ∧
      (∀ j, Alg_102 (G' g) (P.x ∘ T) (t j)) ∧
      ∀ (I : Fin P.n → Fin s) (S : Finset (Fin P.n)), (∀ i, Alg_102 (G' g) (P.x ∘ T) (shift t I S i)) ∧
        Alg_102 (G' g) (P.x ∘ T) (exists_section_derivative_matrix P.aev_100 (t ∘ I)) ∧
        Alg_102 (G' g) (P.x ∘ T) (P.der_117 (shift t I S)) := by
  classical
  have hlo_168 := hG.1
  have hn : P.n ≤ g := log_height_of_extension_laws.arity_le_of_height_index hP
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hlift : ∀ {i x}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hG.le hx hi
  have height_linear_forms_le : ∀ i, g ≤ G^[i] g := fun i => hlo_168.le_iterate_of_growth i g
  set E := reconstruction_field P T hP.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have extended_function_family : ∀ l, E.Inv_100 g fun i => P.aev_100 l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn, by rw [hcard]; exact hn, fun i => ?_⟩
    change Alg_102 g (P.x ∘ T) (P.aev_100 l (P.x (T i)))
    rw [hD i l]
    split_ifs
    · exact alg_103 _ hg
    · exact zero_alg_of_size _ hg
  have h_loc_2086 : ∀ I : Fin P.n → Fin s, Alg_102 (G^[2] g) (P.x ∘ T) (exists_section_derivative_matrix P.aev_100 (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hS.2.1 E (G g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; exact hn.trans (height_linear_forms_le 1))
      fun i l => hS.2.2.2.2.2.2.2.1 E g (P.aev_100 l) (t (I i)) (extended_function_family l) (ht (I i))
  have h_loc_21772 : ∀ I : Fin P.n → Fin s, Alg_102 (G^[3] g) (P.x ∘ T) (b * exists_section_derivative_matrix P.aev_100 (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply']
    exact (hS.1 E (G^[2] g) _ _ (alg_of_size_mono (height_linear_forms_le 2) hb) (h_loc_2086 I)).2.1
  have hshift : ∀ I S i, Alg_102 (G g) (P.x ∘ T) (shift t I S i) := by
    intro I S i
    unfold shift
    split_ifs
    · exact (hS.1 E g _ _ (alg_103 _ hg) (ht (I i))).1
    · exact alg_of_size_mono (height_linear_forms_le 1) (ht (I i))
  refine ⟨⟨by rw [hcard]; exact hn.trans (height_linear_forms_le 3), by rw [Fintype.card_fin]; exact hs.trans (height_linear_forms_le 3),
    fun j => alg_of_size_mono (height_linear_forms_le 3) (ht j)⟩, ⟨by rw [hcard]; exact hn.trans (height_linear_forms_le 3), ?_, h_loc_21772⟩, ?_,
    alg_of_size_mono (hlift (height_linear_forms_le 0) (by norm_num)) hb, fun j => alg_of_size_mono (hlift (height_linear_forms_le 0) (by norm_num)) (ht j),
    fun I S => ⟨fun i => alg_of_size_mono (hlift (i := 1) (by rw [Function.iterate_one]) (by norm_num)) (hshift I S i),
      ?_, ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hlo_168.up (hlo_168.pow_le_span_bounded_monomials (i := 0) (by simpa using hs) (by simpa using hn)) (by norm_num)
  · have h4 : G (G^[3] g) ≤ G^[4] g := by rw [← Function.iterate_succ_apply' G 3]
    have h2 : (P.n + 1) * g ≤ G^[2] g :=
      hlo_168.mat_101 (i := 1) (by have := hlo_168.weight_lt_of_boundary_bound g; simp only [Function.iterate_one]; omega) (height_linear_forms_le 1)
    exact hlift (hlo_168.lev_100 h4 (hlo_168.up h2 (by norm_num))) (by norm_num)
  · exact alg_of_size_mono (hlift le_rfl (by norm_num)) (h_loc_2086 I)
  · have h := (log_height_of_extension_laws.prime_power_window_algebraic_bound hlo_168 hS (height_index_condition_mono (height_linear_forms_le 1) hP) hD
      (alg_of_size_mono (height_linear_forms_le 1) hb) (hshift I S)).1
    rw [← Function.iterate_add_apply] at h
    exact alg_of_size_mono (hlift le_rfl (by norm_num)) h

end w_arith.MonotoneChainCompleteness.local_height_condition_28
