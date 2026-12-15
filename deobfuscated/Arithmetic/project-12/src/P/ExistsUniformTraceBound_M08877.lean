module

public import P.EtaleSolutionProductRatio_M76094
public import P.SquareCornerBounds_M42219

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing
structure FiniteEvaluationScheme (l : ℕ) where
  PrimitiveIdempotentData : Type
  ConjugateIntegralOrder : PrimitiveIdempotentData → Type
  [ist_101 : Fintype PrimitiveIdempotentData] [ite_101 : ∀ k, Fintype (ConjugateIntegralOrder k)]
  base : ∀ k, (ConjugateIntegralOrder k → BoundedLatticePairs l) → DifferentialHeightData
attribute [instance] FiniteEvaluationScheme.ist_101 FiniteEvaluationScheme.ite_101
def FiniteEvaluationScheme.EtaleSolution {l} (𝓜 : FiniteEvaluationScheme l) (Λ : Type) (f : (Λ → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  ∃ (k : 𝓜.PrimitiveIdempotentData) (arg : 𝓜.ConjugateIntegralOrder k → Option Λ) (sh : 𝓜.ConjugateIntegralOrder k → modular_matrix_space l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def bou_103 {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ Mie_100 S μ
def IsSaturated_1 {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace dedekind_bound_1
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def Pol_101 (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ Mie_100 S μ
lemma Pol_101.mono (h : Pol_101 M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : Pol_101 M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, growth_le_of_power_bound c h2⟩
lemma Pol_101.map (h : Pol_101 M S ν) (g : N → α) : Pol_101 M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma Pol_101.comp (h : Pol_101 M S ν) (r : R → R') : Pol_101 M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, joint_weight_filtration_reindex c (Sum.map r id)⟩
lemma Pol_101.const (n : N) : Pol_101 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    joint_weight_filtration_congr joint_weight_filtration_one fun _ => by simp [funext_iff]⟩
lemma Pol_101.wei_100 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, Pol_101 M S (ν i)) :
    Pol_101 (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, joint_weight_filtration_congr (joint_weight_filtration_forall fun i => joint_weight_filtration_reindex (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma Pol_101.exi_114 {ν' : (R → F) → α} (h : Pol_101 M S ν) (h' : Pol_101 M' S' ν') :
    Pol_101 (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    joint_weight_filtration_congr (joint_weight_filtration_and (joint_weight_filtration_reindex c (Sum.map id .inl)) (joint_weight_filtration_reindex c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma Pol_101.pol_100 [Fintype ι] (h : Pol_101 M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    Pol_101 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => valuation_nat_cast_eq_one_of_ne_zero _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), integral_field_realization_norm_of_coords, by simp,
    fun ω => (decode_encode_of_lt_two_pow (hw _ _)).symm, ?_⟩
  have k := Mie_100.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (joint_weight_filtration_reindex c (Sum.map Sum.inl id))
    (independence_of_coordinate_norms (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => integral_field_realization_norm_of_coords (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (joint_weight_filtration_forall fun j => coordinate_dependence_scalar_condition (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _]
          · exact depends_on_one_coordinate.exists_complex_lattice_realization _)
        fun u => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (residual_independence_bound (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _))
  refine joint_weight_filtration_congr (growth_le_of_power_bound k ?_) fun x => indicator_congr ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ decode_encode_of_lt_two_pow (hw _ _), tuple_eq_of_code⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : BlockMatrixModel (Fin z) z}
lemma homogeneous_vanishing_bound_mono (h : c ≤ c') : Γ.hom_100 c ≤ Γ.hom_100 c' := vanishing_bound_le_of_approx h
lemma arithmetic_descent_of_local_bounds (n) : n * Γ.hom_100 c ≤ Γ.hom_100 (n + c) := homogeneous_vanishing_bound_mul_1 n
lemma integral_polynomial_comparison {a b} (h : a ≤ Γ.hom_100 c) (h' : b ≤ Γ.hom_100 c') : a + b ≤ Γ.hom_100 (2 + (c + c')) := vanishing_bound_add h h'
lemma pow_le_homogeneous_vanishing_bound : z ^ c ≤ Γ.hom_100 c := abs_entry_le_vanishing_bound
def fin_orthonormal_basis (Γ : BlockMatrixModel (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := Pol_101 (z ^ (c + 2)) (Γ.hom_100 c) ν
def algebraic_valuation_subring (Γ : BlockMatrixModel (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := Pol_101 (Γ.hom_100 c) (Γ.hom_100 c) ν
lemma fin_orthonormal_basis.mono (h : fin_orthonormal_basis Γ c ν) (hc : c ≤ c') : fin_orthonormal_basis Γ c' ν := Pol_101.mono h (padic_matrix_norm_le_one (by omega)) (homogeneous_vanishing_bound_mono hc)
lemma algebraic_valuation_subring.mono (h : algebraic_valuation_subring Γ c ν) (hc : c ≤ c') : algebraic_valuation_subring Γ c' ν := Pol_101.mono h (homogeneous_vanishing_bound_mono hc) (homogeneous_vanishing_bound_mono hc)
lemma fin_orthonormal_basis.option_equiv_left_rename_some (h : fin_orthonormal_basis Γ c ν) : algebraic_valuation_subring Γ (c + 2) ν := Pol_101.mono h pow_le_homogeneous_vanishing_bound (homogeneous_vanishing_bound_mono (by omega))
lemma algebraic_valuation_subring.up (h : algebraic_valuation_subring Γ c ν) : algebraic_valuation_subring (Γ.up c) 0 ν :=
  Pol_101.mono h (by simp [BlockMatrixModel.up, BlockMatrixModel.hom_100]) (by simp [BlockMatrixModel.up, BlockMatrixModel.hom_100])
lemma fin_orthonormal_basis.map (h : fin_orthonormal_basis Γ c ν) (g : N → α) : fin_orthonormal_basis Γ c fun ω => g (ν ω) := Pol_101.map h g
lemma fin_orthonormal_basis.congr (h : fin_orthonormal_basis Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : fin_orthonormal_basis Γ c ν' := by rwa [funext e]
lemma fin_orthonormal_basis.comp (h : fin_orthonormal_basis Γ c ν) (r : R → R') : fin_orthonormal_basis Γ c fun ω => ν fun i => ω (r i) := Pol_101.comp h r
lemma fin_orthonormal_basis.const (n : N) : fin_orthonormal_basis Γ c fun _ : R → F => n := (Pol_101.const n).mono (padic_matrix_norm_le_one (c := 0) zero_le) zero_le
lemma fin_orthonormal_basis.wei_100 [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, fin_orthonormal_basis Γ c (ν i)) :
    fin_orthonormal_basis Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (Pol_101.wei_100 h).mono (by rw [← pow_mul]; exact padic_matrix_norm_le_one (by nlinarith)) ((arithmetic_descent_of_local_bounds _).trans (homogeneous_vanishing_bound_mono (by nlinarith)))
lemma fin_orthonormal_basis.exi_114 {ν' : (R → F) → α} (h : fin_orthonormal_basis Γ c ν) (h' : fin_orthonormal_basis Γ c' ν') :
    fin_orthonormal_basis Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (Pol_101.exi_114 h h').mono ((int_cast_matrix_mul le_rfl le_rfl).trans (padic_matrix_norm_le_one (by omega))) (integral_polynomial_comparison le_rfl le_rfl)
lemma fin_orthonormal_basis.sum' [Fintype ι] (h : fin_orthonormal_basis Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : WeightedIrreducibilityBounds z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    Pol_101 (2 * m) (Γ.hom_100 (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (Pol_101.pol_100 h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((integral_polynomial_comparison le_rfl ((int_cast_matrix_mul (int_cast_matrix_mul (int_cast_matrix_mul (le_pow_self 400)
    (normalized_inverse_data_add_1 hι (padic_matrix_norm_le_one (c := 0) le_rfl))) le_rfl) (k.trans (int_cast_matrix_mul (le_pow_self 2) hm))).trans pow_le_homogeneous_vanishing_bound)).trans (homogeneous_vanishing_bound_mono (by omega)))
lemma fin_orthonormal_basis.lie_102 [Fintype ι] (h : fin_orthonormal_basis Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : WeightedIrreducibilityBounds z c' ι) :
    fin_orthonormal_basis Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (padic_matrix_norm_le_one (c := 0) zero_le)).mono
    ((int_cast_matrix_mul (le_pow_self 2) le_rfl).trans (padic_matrix_norm_le_one (by omega))) le_rfl
lemma fin_orthonormal_basis.relative_differential_annulus_bound (r : R) : fin_orthonormal_basis Γ 412 fun ω => ω r :=
  (((fin_orthonormal_basis.const (c := 0) ()).lie_102 (fun _ : Unit => r) (fun _ _ t => t = 1) (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma fin_orthonormal_basis.up {n : (R → F) → ℕ} (h : fin_orthonormal_basis Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    fin_orthonormal_basis (Γ.up c') 0 n := by
  have := hz.out
  refine fin_orthonormal_basis.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((homogeneous_vanishing_bound_mono hc).trans (by simp [BlockMatrixModel.up, BlockMatrixModel.hom_100]))) (by simp [hn])
lemma algebraic_valuation_subring.computable_ite {p : (R → F) → Prop} (h : algebraic_valuation_subring Γ c ν) (hp : fin_orthonormal_basis Γ c' p) (g : N → α) (d : α) :
    algebraic_valuation_subring Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _) (m := 1)
    (padic_matrix_norm_le_one (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).exi_114 h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((arithmetic_descent_of_local_bounds 2).trans (homogeneous_vanishing_bound_mono (by omega : _ ≤ c + 2 * c' + 414)))
    ((integral_polynomial_comparison le_rfl le_rfl).trans (homogeneous_vanishing_bound_mono (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [algebraic_valuation_subring] using this

end dedekind_bound_1
end
end Ari_102.PolynomialEliminationData
