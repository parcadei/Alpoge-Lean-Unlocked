module

public import P.Core_M84332

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace specialization_growth_condition_1
universe u

section AdmissibleSubobjectAction
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem binary_map_apply_eq_sum [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction_1 W t x k = ∑ i, t k i • x i := rfl

theorem matrix_mul_action_eq_comp_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction_1 W (s * t) x = arithmeticAction_1 W s (arithmeticAction_1 W t x) := by
  funext m
  simp only [binary_map_apply_eq_sum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem one_matrix_action [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction_1 W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [binary_map_apply_eq_sum, Matrix.one_apply]

theorem witt_action_add [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction_1 W (s + t) x = arithmeticAction_1 W s x + arithmeticAction_1 W t x := by
  funext k
  simp [binary_map_apply_eq_sum, add_smul, Finset.sum_add_distrib]

theorem zero_matrix_action [Fintype ι] (x : ι → W) : arithmeticAction_1 W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [binary_map_apply_eq_sum]

end AdmissibleSubobjectAction

def degree_doubling_matrix {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem mul_column_eq_column_mul_vec {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * degree_doubling_matrix v = degree_doubling_matrix (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem subobject_ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem mem_adjoin_inv_iff_mul_pow_mem {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem mem_matrix_preimage_iff {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.exi_108 t).1 ↔ arithmeticAction_1 M.W t x ∈ B.1 := Iff.rfl
theorem aeval_mem_submodule_pow {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [int_102.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem top_pow_eq_top : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => aeval_mem_submodule_pow.2 fun _ => trivial

theorem ring_map_comp_compatible (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine subobject_ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, matrix_mul_action_eq_comp_apply s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (matrix_mul_action_eq_comp_apply s t x).symm⟩

theorem map_one_1 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine subobject_ext fun z => ⟨?_, fun hz => ⟨z, hz, one_matrix_action z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [one_matrix_action]

theorem comap_valuation_eq_one_iff_3 [DecidableEq ι] (A : M.Sub ι) : A.exi_108 (1 : Matrix ι ι R) = A :=
  subobject_ext fun z => by rw [mem_matrix_preimage_iff, one_matrix_action]

theorem matrix_comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).exi_108 t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem matrix_action_mem_power {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    arithmeticAction_1 M.W t x ∈ (U.pow κ).1 := by
  refine aeval_mem_submodule_pow.2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction_1 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [binary_map_apply_eq_sum]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (aeval_mem_submodule_pow.1 hx i)

theorem mem_pow_unit_iff {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  aeval_mem_submodule_pow.trans ⟨fun h => h (), fun h _ => h⟩

theorem doubling_action_mem_power {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    arithmeticAction_1 M.W (degree_doubling_matrix v) x ∈ (U.pow ι).1 := matrix_action_mem_power _ (mem_pow_unit_iff.2 hx)

end Sub

structure MatrixSplittingConditions {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  exists_etale_factorization_1 : s * r = 1
  scalar_mul_matrix_eq_zero : s * degree_doubling_matrix c = 0
  exists_int_of_linear_tests : r * s + degree_doubling_matrix c * d = 1

namespace MatrixSplittingConditions
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem derivation_valuation_bound_mono {R' : Type} [CommRing R'] (f : R →+* R') (h : MatrixSplittingConditions s r c d) :
    MatrixSplittingConditions (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  exists_etale_factorization_1 := by rw [← Matrix.map_mul, h.exists_etale_factorization_1, Matrix.map_one _ f.map_zero f.map_one]
  scalar_mul_matrix_eq_zero := by
    have : degree_doubling_matrix (fun i => f (c i)) = (degree_doubling_matrix c).map f := rfl
    rw [this, ← Matrix.map_mul, h.scalar_mul_matrix_eq_zero, Matrix.map_zero _ f.map_zero]
  exists_int_of_linear_tests := by
    have : degree_doubling_matrix (fun i => f (c i)) = (degree_doubling_matrix c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.exists_int_of_linear_tests,
      Matrix.map_one _ f.map_zero f.map_one]

theorem action_left_inverse (h : MatrixSplittingConditions s r c d) (y : κ → M.W) : arithmeticAction_1 M.W s (arithmeticAction_1 M.W r y) = y := by
  rw [← matrix_mul_action_eq_comp_apply, h.exists_etale_factorization_1, one_matrix_action]

theorem action_column_eq_zero (h : MatrixSplittingConditions s r c d) (z : Unit → M.W) : arithmeticAction_1 M.W s (arithmeticAction_1 M.W (degree_doubling_matrix c) z) = 0 := by
  rw [← matrix_mul_action_eq_comp_apply, h.scalar_mul_matrix_eq_zero, zero_matrix_action]

theorem action_column_left_inverse (h : MatrixSplittingConditions s r c d) {x : ι → M.W} (hx : arithmeticAction_1 M.W s x = 0) :
    arithmeticAction_1 M.W (degree_doubling_matrix c) (arithmeticAction_1 M.W d x) = x := by
  have := witt_action_add (r * s) (degree_doubling_matrix c * d) x
  rw [h.exists_int_of_linear_tests, one_matrix_action, matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem map_inf_preimage_eq (h : MatrixSplittingConditions s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.exi_108 s).map s = Y := by
  refine subobject_ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨arithmeticAction_1 M.W r y, ⟨matrix_action_mem_power r (hY hy), ?_⟩, h.action_left_inverse y⟩
    exact mem_matrix_preimage_iff.2 ((h.action_left_inverse y).symm ▸ hy)

theorem inf_preimage_sup_gradient (h : MatrixSplittingConditions s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.homogeneous_gradient_estimate u).exi_108 s = (U.pow ι ⊓ B.exi_108 s) ⊔ U.homogeneous_gradient_estimate (r.mulVec u) := by
  have hs : ∀ z, arithmeticAction_1 M.W s (arithmeticAction_1 M.W (degree_doubling_matrix (r.mulVec u)) z) = arithmeticAction_1 M.W (degree_doubling_matrix u) z := fun z => by
    rw [← mul_column_eq_column_mul_vec, matrix_mul_action_eq_comp_apply, h.action_left_inverse]
  refine subobject_ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 (mem_matrix_preimage_iff.1 hx')
    refine mem_adjoin_inv_iff_mul_pow_mem.2 ⟨x - arithmeticAction_1 M.W (degree_doubling_matrix (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (doubling_action_mem_power _ hz)
    · change arithmeticAction_1 M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 hx
    refine ⟨Submodule.add_mem _ hy (doubling_action_mem_power _ hz), ?_⟩
    change arithmeticAction_1 M.W s _ ∈ (B ⊔ U.homogeneous_gradient_estimate u).1
    rw [map_add]
    exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem inf_comap_map_eq_sup (h : MatrixSplittingConditions s r c d) {Z : M.Sub ι} (int_109 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).exi_108 s = Z ⊔ U.homogeneous_gradient_estimate c := by
  refine subobject_ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, log_height_le_of_size_bound⟩
    have exists_det_difference_representation : arithmeticAction_1 M.W s (x - z) = 0 := by rw [map_sub, log_height_le_of_size_bound, sub_self]
    have hd : arithmeticAction_1 M.W d (x - z) ∈ U.1 := mem_pow_unit_iff.1 (matrix_action_mem_power d (Submodule.sub_mem _ hx (int_109 hz)))
    exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨z, hz, x - z, ⟨_, hd, h.action_column_left_inverse exists_det_difference_representation⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 hx
    refine ⟨Submodule.add_mem _ (int_109 hz) (doubling_action_mem_power _ hw), z, hz, ?_⟩
    have := h.action_column_eq_zero (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end MatrixSplittingConditions

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem rel_sup_eq_exp_increment (M : RelativeSubmoduleMeasure.{u} R) (A B : M.toint_102.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [map_one_1, comap_valuation_eq_one_iff_3] at this

theorem MatrixSplittingConditions.rel_inf_preimage_eq (h : MatrixSplittingConditions s r c d) (M : RelativeSubmoduleMeasure.{u} R) (U : M.toint_102.Sub Unit) {Y : M.toint_102.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toint_102.Sub κ) :
    M.rel (U.pow ι ⊓ Y.exi_108 s) (U.pow ι ⊓ B.exi_108 s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.exi_108 s) B
  rw [h.map_inf_preimage_eq U hY, rel_sup_eq_exp_increment] at h1
  rw [h1, ← M.rel_inf_right, ← M.rel_inf_right _ (B.exi_108 s), ← inf_inf_distrib_left, inf_assoc]

theorem MatrixSplittingConditions.relative_measure_map_formula (h : MatrixSplittingConditions s r c d) (M : Fin_101.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : Fin_101.eta_100 (M := M) (T.exi_108 s) = Fin_101.eta_100 T + M.paired_integrals_eq_diagonal := by
  have key : ∀ T : M.Sub κ, Fin_101.eta_100 (M := M) (T.exi_108 s) =
      Fin_101.eta_100 T + Fin_101.eta_100 (M := M) (int_102.Sub.exi_108 s (⊥ : M.Sub κ)) := fun T => by
    have is_unit_of_matrix_base_change := h.map_inf_preimage_eq (⊤ : M.Sub Unit) (Y := T) (le_top.trans top_pow_eq_top.ge)
    rw [top_pow_eq_top, top_inf_eq] at is_unit_of_matrix_base_change
    have exists_det_difference_representation : T.exi_108 s ⊓ int_102.Sub.exi_108 s ⊥ = int_102.Sub.exi_108 s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [Fin_101.weight_eq_map_add_inf_ker s (T.exi_108 s), is_unit_of_matrix_base_change, exists_det_difference_representation]
  have htop := key ⊤
  rw [matrix_comap_top, Fin_101.rank_top_eq_card, Fin_101.rank_top_eq_card, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end specialization_growth_condition_1
end Ari_102
