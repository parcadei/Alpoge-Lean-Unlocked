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
    arithmeticAction_1 W (s * t) x = arithmeticAction_1 W s (arithmeticAction_1 W t x) := Ari_102.matrix_mul_action_eq_comp_apply s t x

theorem one_matrix_action [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction_1 W (1 : Matrix ι ι R) x = x := Ari_102.one_matrix_action x

theorem witt_action_add [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction_1 W (s + t) x = arithmeticAction_1 W s x + arithmeticAction_1 W t x := Ari_102.witt_action_add s t x

theorem zero_matrix_action [Fintype ι] (x : ι → W) : arithmeticAction_1 W (0 : Matrix κ ι R) x = 0 := Ari_102.zero_matrix_action x

end AdmissibleSubobjectAction

def degree_doubling_matrix {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem mul_column_eq_column_mul_vec {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * degree_doubling_matrix v = degree_doubling_matrix (t.mulVec v) := by ext i j; simp [degree_doubling_matrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]

section Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem subobject_ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem mem_adjoin_inv_iff_mul_pow_mem {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := Submodule.mem_sup
theorem mem_matrix_preimage_iff {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.exi_108 t).1 ↔ arithmeticAction_1 M.W t x ∈ B.1 := Iff.rfl
theorem aeval_mem_submodule_pow {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := int_102.Sub.aeval_mem_submodule_pow

theorem top_pow_eq_top : (⊤ : M.Sub Unit).pow ι = ⊤ := int_102.Sub.mul_pow_factorization

theorem ring_map_comp_compatible (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := int_102.Sub.ring_map_comp_compatible s t A

theorem map_one_1 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := int_102.Sub.map_one_1 A

theorem comap_valuation_eq_one_iff_3 [DecidableEq ι] (A : M.Sub ι) : A.exi_108 (1 : Matrix ι ι R) = A := int_102.Sub.comap_valuation_eq_one_iff_3 A

theorem matrix_comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).exi_108 t = ⊤ := int_102.Sub.matrix_comap_top t

theorem matrix_action_mem_power {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    arithmeticAction_1 M.W t x ∈ (U.pow κ).1 := by
  rw [int_102.Sub.aeval_mem_submodule_pow] at hx ⊢
  intro k
  have e : (fun _ : Unit => arithmeticAction_1 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by funext u; simp [Ari_102.binary_map_apply_eq_sum, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

theorem mem_pow_unit_iff {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 := by rw [int_102.Sub.aeval_mem_submodule_pow]; exact ⟨fun hx => hx (), fun hx _ => hx⟩

theorem doubling_action_mem_power {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    arithmeticAction_1 M.W (degree_doubling_matrix v) x ∈ (U.pow ι).1 := matrix_action_mem_power (degree_doubling_matrix v) (mem_pow_unit_iff.2 hx)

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
    MatrixSplittingConditions (s.map f) (r.map f) (fun i => f (c i)) (d.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.exists_etale_factorization_1, Matrix.map_one _ f.map_zero f.map_one]
  · change s.map f * (degree_doubling_matrix c).map f = 0
    rw [← Matrix.map_mul, h.scalar_mul_matrix_eq_zero, Matrix.map_zero _ f.map_zero]
  · change r.map f * s.map f + (degree_doubling_matrix c).map f * d.map f = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.exists_int_of_linear_tests,
      Matrix.map_one _ f.map_zero f.map_one]

theorem action_left_inverse (h : MatrixSplittingConditions s r c d) (y : κ → M.W) : arithmeticAction_1 M.W s (arithmeticAction_1 M.W r y) = y := by rw [← Ari_102.matrix_mul_action_eq_comp_apply, h.exists_etale_factorization_1, Ari_102.one_matrix_action]

theorem action_column_eq_zero (h : MatrixSplittingConditions s r c d) (z : Unit → M.W) : arithmeticAction_1 M.W s (arithmeticAction_1 M.W (degree_doubling_matrix c) z) = 0 := by rw [← Ari_102.matrix_mul_action_eq_comp_apply, h.scalar_mul_matrix_eq_zero, Ari_102.zero_matrix_action]

theorem action_column_left_inverse (h : MatrixSplittingConditions s r c d) {x : ι → M.W} (hx : arithmeticAction_1 M.W s x = 0) :
    arithmeticAction_1 M.W (degree_doubling_matrix c) (arithmeticAction_1 M.W d x) = x := by
  have e := congrArg (fun t : Matrix ι ι R => arithmeticAction_1 M.W t x) h.exists_int_of_linear_tests
  simpa only [Ari_102.witt_action_add, Ari_102.matrix_mul_action_eq_comp_apply, Ari_102.one_matrix_action, hx, map_zero, zero_add] using e

variable (U : M.Sub Unit)

theorem map_inf_preimage_eq (h : MatrixSplittingConditions s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.exi_108 s).map s = Y := by
  rw [int_102.Sub.map_inf_comap]
  exact inf_eq_right.2 fun y hy => ⟨arithmeticAction_1 M.W r y, matrix_action_mem_power r (hY hy), h.action_left_inverse y⟩

theorem inf_preimage_sup_gradient (h : MatrixSplittingConditions s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.homogeneous_gradient_estimate u).exi_108 s = (U.pow ι ⊓ B.exi_108 s) ⊔ U.homogeneous_gradient_estimate (r.mulVec u) := by
  have wed_100 : ∀ (v : ι → R) (w : M.W), (fun i => v i • w) = arithmeticAction_1 M.W (degree_doubling_matrix v) (fun _ : Unit => w) := by intro v w; funext i; simp [Ari_102.binary_map_apply_eq_sum, degree_doubling_matrix]
  have hs : ∀ w : M.W, arithmeticAction_1 M.W s (fun i => r.mulVec u i • w) = fun k => u k • w := by
    intro w
    have hu : (fun k => u k • w) = arithmeticAction_1 M.W (degree_doubling_matrix u) (fun _ : Unit => w) := by funext k; simp [Ari_102.binary_map_apply_eq_sum, degree_doubling_matrix]
    rw [wed_100 (r.mulVec u) w, hu, ← Ari_102.matrix_mul_action_eq_comp_apply, mul_column_eq_column_mul_vec, Matrix.mulVec_mulVec, h.exists_etale_factorization_1, Matrix.one_mulVec]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((B ⊔ U.homogeneous_gradient_estimate u).exi_108 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.1 (int_102.Sub.mem_matrix_preimage_iff.1 hxs)
    obtain ⟨w, hw, rfl⟩ := int_102.Sub.mem_scalar_family_iff.1 hz
    have hcol : (fun i => r.mulVec u i • w) ∈ (U.pow ι).1 := by
      rw [wed_100]
      exact doubling_action_mem_power _ hw
    refine Submodule.mem_sup.2 ⟨x - fun i => r.mulVec u i • w, ?_, _, int_102.Sub.mem_scalar_family_iff.2 ⟨w, hw, rfl⟩, sub_add_cancel _ _⟩
    refine Submodule.mem_inf.2 ⟨sub_mem hxU hcol, ?_⟩
    show arithmeticAction_1 M.W s (x - fun i => r.mulVec u i • w) ∈ B.1
    rw [map_sub, hs, ← hbz, add_sub_cancel_right]
    exact hb
  · refine sup_le (inf_le_inf_left _ (int_102.Sub.monotone_setoid_comap s le_sup_left)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := int_102.Sub.mem_scalar_family_iff.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [wed_100]
      exact doubling_action_mem_power _ hw
    · show arithmeticAction_1 M.W s (fun i => r.mulVec u i • w) ∈ (B ⊔ U.homogeneous_gradient_estimate u).1
      rw [hs]
      exact Submodule.mem_sup_right (int_102.Sub.mem_scalar_family_iff.2 ⟨w, hw, rfl⟩)

theorem inf_comap_map_eq_sup (h : MatrixSplittingConditions s r c d) {Z : M.Sub ι} (int_109 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).exi_108 s = Z ⊔ U.homogeneous_gradient_estimate c := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((Z.map s).exi_108 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨z, hz, hzx⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 (int_102.Sub.mem_matrix_preimage_iff.1 hxs)
    have h_loc_11508 : z ∈ (U.pow ι).1 := int_109 hz
    have hk : arithmeticAction_1 M.W s (x - z) = 0 := by rw [map_sub, hzx, sub_self]
    have hd : arithmeticAction_1 M.W d (x - z) ∈ U.1 := mem_pow_unit_iff.1 (matrix_action_mem_power d (sub_mem hxU h_loc_11508))
    have hcol : x - z ∈ (U.homogeneous_gradient_estimate c).1 := ⟨_, hd, h.action_column_left_inverse hk⟩
    exact Submodule.mem_sup.2 ⟨z, hz, x - z, hcol, add_sub_cancel _ _⟩
  · refine sup_le (le_inf int_109 (int_102.Sub.map_le_iff_le_comap_2.1 le_rfl)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hx
    refine Submodule.mem_inf.2 ⟨doubling_action_mem_power c hw, ?_⟩
    show arithmeticAction_1 M.W s (arithmeticAction_1 M.W (degree_doubling_matrix c) w) ∈ (Z.map s).1
    rw [h.action_column_eq_zero]
    exact zero_mem _

end MatrixSplittingConditions

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem rel_sup_eq_exp_increment (M : RelativeSubmoduleMeasure.{u} R) (A B : M.toint_102.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have e := M.rel_map (1 : Matrix ι ι R) A B
  rwa [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] at e

theorem MatrixSplittingConditions.rel_inf_preimage_eq (h : MatrixSplittingConditions s r c d) (M : RelativeSubmoduleMeasure.{u} R) (U : M.toint_102.Sub Unit) {Y : M.toint_102.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toint_102.Sub κ) :
    M.rel (U.pow ι ⊓ Y.exi_108 s) (U.pow ι ⊓ B.exi_108 s) = M.rel Y B := by
  have hP : U.pow ι ⊓ Y.exi_108 s ≤ U.pow ι := inf_le_left
  calc M.rel (U.pow ι ⊓ Y.exi_108 s) (U.pow ι ⊓ B.exi_108 s)
      = M.rel (U.pow ι ⊓ Y.exi_108 s) ((U.pow ι ⊓ Y.exi_108 s) ⊓ (U.pow ι ⊓ B.exi_108 s)) :=
        (M.rel_inf_right _ _).symm
    _ = M.rel (U.pow ι ⊓ Y.exi_108 s) ((U.pow ι ⊓ Y.exi_108 s) ⊓ B.exi_108 s) := by
        rw [← inf_assoc, inf_eq_left.2 hP]
    _ = M.rel (U.pow ι ⊓ Y.exi_108 s) (B.exi_108 s) := M.rel_inf_right _ _
    _ = M.rel ((U.pow ι ⊓ Y.exi_108 s).map s ⊔ B) B := (M.rel_map s _ _).symm
    _ = M.rel Y B := by rw [h.map_inf_preimage_eq U hY, rel_sup_eq_exp_increment]

theorem MatrixSplittingConditions.relative_measure_map_formula (h : MatrixSplittingConditions s r c d) (M : Fin_101.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : Fin_101.eta_100 (M := M) (T.exi_108 s) = Fin_101.eta_100 T + M.paired_integrals_eq_diagonal := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by
    have e := h.map_inf_preimage_eq (⊤ : M.Sub Unit) (Y := ⊤) (by simp)
    rwa [top_pow_eq_top, matrix_comap_top, inf_top_eq] at e
  have exists_det_difference_representation : Fin_101.eta_100 (M := M) ((⊥ : M.Sub κ).exi_108 s) = M.paired_integrals_eq_diagonal := by
    have e := Fin_101.weight_eq_map_add_inf_ker (M := M) s (⊤ : M.Sub ι)
    rw [hsurj, top_inf_eq, Fin_101.rank_top_eq_card, Fin_101.rank_top_eq_card, hc] at e
    push_cast at e
    linear_combination -e
  have e := Fin_101.weight_eq_map_add_inf_ker (M := M) s (T.exi_108 s)
  rw [int_102.Sub.map_inf_preimage_eq, hsurj, top_inf_eq, inf_eq_right.2 (int_102.Sub.monotone_setoid_comap s bot_le), exists_det_difference_representation] at e
  exact e

end Rel

end specialization_growth_condition_1
end Ari_102
