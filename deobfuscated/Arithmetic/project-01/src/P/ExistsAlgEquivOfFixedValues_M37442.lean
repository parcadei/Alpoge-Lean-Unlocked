import P.DifferentialGeneratingSystem_M97374

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.ModularMatrix
open AbelianSetting_1 CategoryTheory MonObj Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

def exists_alg_equiv_of_fixed_values (v : GL α ℤ) (a : Matrix α α ℤ) : Matrix α α ℤ := v.1 * a * v⁻¹.1

theorem conjugation_eq_of_commute (v : GL α ℤ) (a : Matrix α α ℤ) : v⁻¹.1 * exists_alg_equiv_of_fixed_values v a * v.1 = a := by
  simp only [exists_alg_equiv_of_fixed_values, Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, Matrix.mul_one]

theorem conjugate_inverse_conjugate (v : GL α ℤ) (a : Matrix α α ℤ) : exists_alg_equiv_of_fixed_values v (v⁻¹.1 * a * v.1) = a := by
  simp only [exists_alg_equiv_of_fixed_values, Matrix.mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, Matrix.mul_one]

theorem local_matrix_data_mul_1 (v : GL α ℤ) (a b : Matrix α α ℤ) : exists_alg_equiv_of_fixed_values v (a * b) = exists_alg_equiv_of_fixed_values v a * exists_alg_equiv_of_fixed_values v b := by
  simp only [exists_alg_equiv_of_fixed_values, Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem subspace_image_valuation_add (v : GL α ℤ) (a b : Matrix α α ℤ) : exists_alg_equiv_of_fixed_values v (a + b) = exists_alg_equiv_of_fixed_values v a + exists_alg_equiv_of_fixed_values v b := by
  simp only [exists_alg_equiv_of_fixed_values, Matrix.mul_add, Matrix.add_mul]

theorem eval2_pderiv_sum_smul_map {a b : Matrix α α ℤ} (h : ∀ n : ℕ+, ∀ p : α → ZMod n, local_parameter (ZMod n) a *ᵥ p = local_parameter (ZMod n) b *ᵥ p) :
    a = b := by
  ext x y
  let n : ℕ+ := ⟨(b x y - a x y).natAbs + 1, Nat.succ_pos _⟩
  have h2 := congrFun (h n (Pi.single y 1)) x
  simp only [mulVec_single_one, local_parameter, col_apply, map_apply] at h2
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub (a x y) (b x y) (n : ℕ)).1 h2
  have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by
    rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  omega

variable {F : Type} [Field F] {i : F →+* Algebraic_1} {G : matrix_entry_transform F} {t : WeightedColumnData α (TorusCoordinateRealization i G)}

theorem lift_unique_of_jacobian (ht : UniversalFiniteLift t) {f : G ⟶ G} {a b : Matrix α α ℤ} (ha : InvolutionPreservingRepresentation t t f a) (hb : InvolutionPreservingRepresentation t t f b) :
    a = b :=
  eval2_pderiv_sum_smul_map fun n p => Multiplicative.ofAdd.injective ((ht n).1 ((ha n p).symm.trans (hb n p)))

theorem comp {f f' : G ⟶ G} {a b : Matrix α α ℤ} (ha : InvolutionPreservingRepresentation t t f a) (hb : InvolutionPreservingRepresentation t t f' b) :
    InvolutionPreservingRepresentation t t (f ≫ f') (b * a) := by
  intro n p
  have e : (f ≫ f').hom.hom = f.hom.hom ≫ f'.hom.hom := rfl
  rw [e, ← Category.assoc, ha n p, hb n, local_parameter_mul, ← mulVec_mulVec]

theorem add {f f' f'' : G ⟶ G} {a b : Matrix α α ℤ} (ha : InvolutionPreservingRepresentation t t f a) (hb : InvolutionPreservingRepresentation t t f' b)
    (h : f''.hom.hom = f.hom.hom * f'.hom.hom) : InvolutionPreservingRepresentation t t f'' (a + b) := by
  intro n p
  rw [h, MonObj.comp_mul, ha n p, hb n p, ← map_mul (t n), local_parameter_add, add_mulVec, ofAdd_add]

end TorsionPoints_1.P.ModularMatrix

open TorsionPoints_1.P.ModularMatrix in
theorem TorsionPoints_1.P.tendsto_div_zero_of_mul_lt_denominator : TorsionPoints_1.arithmetic_geometry_condition_9 := by
  intro F α _ _ _ i G t U v O ht D hO
  have h_loc_13633 : ∀ a : O, ∃ f, InvolutionPreservingRepresentation t t f (exists_alg_equiv_of_fixed_values v a) := fun a => D.mor _ ((hO a).1 a.2)
  let φ : O → (G ⟶ G) := fun a => (h_loc_13633 a).choose
  have hφ : ∀ a : O, InvolutionPreservingRepresentation t t (φ a) (exists_alg_equiv_of_fixed_values v a) := fun a => (h_loc_13633 a).choose_spec
  have inj : Function.Injective φ := by
    intro a b h
    have h1 : exists_alg_equiv_of_fixed_values v a = exists_alg_equiv_of_fixed_values v b := lift_unique_of_jacobian ht (hφ a) (by rw [h]; exact hφ b)
    apply Subtype.ext
    rw [← conjugation_eq_of_commute v a, h1, conjugation_eq_of_commute]
  have surj : Function.Surjective φ := by
    intro f
    obtain ⟨a, ha, hf, -⟩ := D.mat f
    have hm : v⁻¹.1 * a * v.1 ∈ O := (hO _).2 (by
      show exists_alg_equiv_of_fixed_values v (v⁻¹.1 * a * v.1) ∈ U
      rw [conjugate_inverse_conjugate]; exact ha)
    refine ⟨⟨v⁻¹.1 * a * v.1, hm⟩, ?_⟩
    have h2 := hφ ⟨v⁻¹.1 * a * v.1, hm⟩
    rw [show exists_alg_equiv_of_fixed_values v ((⟨v⁻¹.1 * a * v.1, hm⟩ : O) : Matrix α α ℤ) = a from conjugate_inverse_conjugate v a] at h2
    exact D.ext _ _ a h2 hf
  let e := Equiv.ofBijective φ ⟨inj, surj⟩
  have he : ∀ x, e x = φ x := fun _ => rfl
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · rw [he, he, he]
    apply D.ext _ _ (exists_alg_equiv_of_fixed_values v ((a * b : O) : Matrix α α ℤ)) (hφ _)
    rw [Subring.coe_mul, local_matrix_data_mul_1]
    exact comp (hφ b) (hφ a)
  · rw [he, he, he]
    obtain ⟨f'', hf''⟩ := D.add (φ a) (φ b)
    have h5 : φ (a + b) = f'' := D.ext _ _ _ (hφ (a + b)) (by
      rw [Subring.coe_add, subspace_image_valuation_add]; exact add (hφ a) (hφ b) hf'')
    rw [h5, hf'']
