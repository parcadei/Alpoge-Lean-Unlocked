import Mathlib
import P.IntegralLieBracketBasis_M19799

set_option autoImplicit false

namespace finite_scale_index.growth_subalgebra
open Matrix

variable {n : ℕ} (L : IntegralLieBracket n)

theorem ad_entry_eq_sum (R : Type) [CommRing R] (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem ad_add_6 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  ext k j; simp [ad_entry_eq_sum, add_mul, Finset.sum_add_distrib]

theorem ad_smul_5 (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  ext k j; simp [ad_entry_eq_sum, Finset.mul_sum, mul_assoc]

theorem ad_mul_vec_self (x : Fin n → ℚ) : ad L ℚ x *ᵥ x = 0 := by
  funext k
  have h1 : (ad L ℚ x *ᵥ x) k = ∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    simp only [mulVec, dotProduct, ad_entry_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j, ∑ i, x i * x j * (L.c i k j : ℚ)) = -∑ j, ∑ i, x i * x j * (L.c i k j : ℚ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L.alt j i k]; push_cast; ring
  rw [h1, Pi.zero_apply]; linarith

theorem rational_structure_matrix_commutator (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ)) =
      ∑ k, (L.c i k j : ℚ) • (L.c k).map (Int.cast : ℤ → ℚ) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h ⊢
  exact_mod_cast h

theorem ad_commutator_eq_ad_bracket (x y : Fin n → ℚ) :
    ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x = ad L ℚ (ad L ℚ x *ᵥ y) := by
  have hx : ad L ℚ x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  have hy : ad L ℚ y = ∑ j, y j • (L.c j).map (Int.cast : ℤ → ℚ) := rfl
  have lhs : ad L ℚ x * ad L ℚ y - ad L ℚ y * ad L ℚ x =
      ∑ i, ∑ j, (x i * y j) • (((L.c i).map (Int.cast : ℤ → ℚ)) * ((L.c j).map (Int.cast : ℤ → ℚ)) -
      ((L.c j).map (Int.cast : ℤ → ℚ)) * ((L.c i).map (Int.cast : ℤ → ℚ))) := by
    rw [hx, hy, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [lhs]
  simp only [rational_structure_matrix_commutator, Finset.smul_sum, smul_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ad_entry_eq_sum, mulVec, dotProduct, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.map_apply]; ring

theorem ad_add_mul_vec_1 (x y z : Fin n → ℚ) : ad L ℚ (x + y) *ᵥ z = ad L ℚ x *ᵥ z + ad L ℚ y *ᵥ z := by
  rw [ad_add_6, add_mulVec]

theorem ad_mul_vec_jacobi (x y z : Fin n → ℚ) :
    ad L ℚ x *ᵥ (ad L ℚ y *ᵥ z) = ad L ℚ (ad L ℚ x *ᵥ y) *ᵥ z + ad L ℚ y *ᵥ (ad L ℚ x *ᵥ z) := by
  rw [← ad_commutator_eq_ad_bracket, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; abel

def integral_lie_carrier (_L : IntegralLieBracket n) : Type := Fin n → ℚ

instance : AddCommGroup (integral_lie_carrier L) := inferInstanceAs (AddCommGroup (Fin n → ℚ))
instance : Module ℚ (integral_lie_carrier L) := inferInstanceAs (Module ℚ (Fin n → ℚ))
instance : FiniteDimensional ℚ (integral_lie_carrier L) := inferInstanceAs (FiniteDimensional ℚ (Fin n → ℚ))

instance : LieRing (integral_lie_carrier L) where
  __ := (inferInstance : AddCommGroup (integral_lie_carrier L))
  bracket x y := (ad L ℚ x *ᵥ y : Fin n → ℚ)
  add_lie x y z := ad_add_mul_vec_1 L x y z
  lie_add x y z := mulVec_add (ad L ℚ x) (y : Fin n → ℚ) z
  lie_self x := ad_mul_vec_self L x
  leibniz_lie x y z := ad_mul_vec_jacobi L x y z

instance : LieAlgebra ℚ (integral_lie_carrier L) where
  lie_smul a x y := mulVec_smul (ad L ℚ x) a (y : Fin n → ℚ)

theorem integral_lie_bracket_eq_ad (x y : integral_lie_carrier L) : ⁅x, y⁆ = (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) := rfl

end finite_scale_index.growth_subalgebra

namespace finite_scale_index.growth_subalgebra
open Matrix

noncomputable section
variable {n : ℕ} (L : IntegralLieBracket n)

theorem lie_action_eq_ad_mul_vec (x v : integral_lie_carrier L) :
    LieModule.toEnd ℚ (integral_lie_carrier L) (integral_lie_carrier L) x v = (ad L ℚ x *ᵥ (v : Fin n → ℚ) : Fin n → ℚ) := rfl

def rational_coordinate_basis : Module.Basis (Fin n) ℚ (integral_lie_carrier L) := Pi.basisFun ℚ (Fin n)

theorem rational_basis_eq_single (j : Fin n) : (rational_coordinate_basis L j : Fin n → ℚ) = Pi.single j 1 :=
  Pi.basisFun_apply ℚ (Fin n) j

theorem rational_coordinate_basis_repr (v : integral_lie_carrier L) (i : Fin n) : (rational_coordinate_basis L).repr v i = (v : Fin n → ℚ) i :=
  Pi.basisFun_repr ℚ (Fin n) v i

theorem to_matrix_lie_to_end_eq_ad (x : integral_lie_carrier L) :
    LinearMap.toMatrix (rational_coordinate_basis L) (rational_coordinate_basis L) (LieModule.toEnd ℚ (integral_lie_carrier L) (integral_lie_carrier L) x) = ad L ℚ x := by
  ext i j
  rw [LinearMap.toMatrix_apply, rational_coordinate_basis_repr, lie_action_eq_ad_mul_vec, rational_basis_eq_single]
  simp [mulVec_single]

theorem killing_form_eq_trace_ad_mul_4 (x y : integral_lie_carrier L) :
    killingForm ℚ (integral_lie_carrier L) x y = (ad L ℚ x * ad L ℚ y).trace := by
  rw [killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ (rational_coordinate_basis L),
    LinearMap.toMatrix_comp (rational_coordinate_basis L) (rational_coordinate_basis L) (rational_coordinate_basis L), to_matrix_lie_to_end_eq_ad, to_matrix_lie_to_end_eq_ad]

theorem ad_single_eq_structure_matrix_2 (R : Type) [CommRing R] (j : Fin n) :
    ad L R (Pi.single j 1) = (L.c j).map (Int.cast : ℤ → R) := by
  ext a b
  simp [ad_entry_eq_sum, Pi.single_apply]

theorem killing_matrix_entry_eq_trace_product (i j : Fin n) :
    scaled_mul_mem_filtration L ℚ i j = ((L.c i).map (Int.cast : ℤ → ℚ) * (L.c j).map (Int.cast : ℤ → ℚ)).trace := by
  simp only [scaled_mul_mem_filtration, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem killing_form_basis_eq_vec_mul (x : integral_lie_carrier L) (j : Fin n) :
    killingForm ℚ (integral_lie_carrier L) x (rational_coordinate_basis L j) = ((x : Fin n → ℚ) ᵥ* scaled_mul_mem_filtration L ℚ) j := by
  rw [killing_form_eq_trace_ad_mul_4]
  have : ad L ℚ (rational_coordinate_basis L j : Fin n → ℚ) = (L.c j).map (Int.cast : ℤ → ℚ) := by
    rw [rational_basis_eq_single, ad_single_eq_structure_matrix_2]
  rw [this]
  simp only [vecMul, dotProduct, killing_matrix_entry_eq_trace_product]
  have hx : ad L ℚ x = ∑ i, (x : Fin n → ℚ) i • (L.c i).map (Int.cast : ℤ → ℚ) := rfl
  rw [hx, Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace_smul]

instance is_killing_of_det_ne_zero_1 [Fact ((scaled_mul_mem_filtration L ℚ).det ≠ 0)] : LieAlgebra.IsKilling ℚ (integral_lie_carrier L) := by
  constructor
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have wed_100 : (x : Fin n → ℚ) ᵥ* scaled_mul_mem_filtration L ℚ = 0 := by
    funext j
    rw [Pi.zero_apply, ← killing_form_basis_eq_vec_mul]
    have h := hx (rational_coordinate_basis L j) (LieSubmodule.mem_top _)
    rwa [LieModule.traceForm_comm] at h
  have h0 : (x : Fin n → ℚ) = 0 := Matrix.eq_zero_of_vecMul_eq_zero (Fact.out) wed_100
  rw [LieSubmodule.mem_bot]
  exact h0

end
end finite_scale_index.growth_subalgebra

namespace finite_scale_index.growth_subalgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : IntegralLieBracket n) (S : Set (Fin n))

structure DiagonalVanishingSet : Prop where
  diag : ∀ i ∈ S, (L.c i).IsDiag
  iff : ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0

def rational_coordinate_functional (j : Fin n) (x : Fin n → ℚ) : ℚ := ∑ i, x i * (L.c i j j : ℚ)

variable [Fact (DiagonalVanishingSet L S)]

theorem coordinate_mul_off_diagonal_eq_zero {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) (i : Fin n) {j p : Fin n} (hpj : j ≠ p) :
    x i * (L.c i j p : ℚ) = 0 := by
  by_cases hi : i ∈ S
  · rw [((Fact.out : DiagonalVanishingSet L S).diag i hi) hpj]; simp
  · rw [hx i hi, zero_mul]

theorem adjoint_diagonal_of_supported (x v : Fin n → ℚ) (hx : ∀ j ∉ S, x j = 0) :
    ad L ℚ x *ᵥ v = fun j => rational_coordinate_functional L j x * v j := by
  funext j
  simp only [mulVec, dotProduct, ad_entry_eq_sum, rational_coordinate_functional]
  rw [Finset.sum_eq_single j]
  · intro p _ hp
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [coordinate_mul_off_diagonal_eq_zero L S hx i (Ne.symm hp), zero_mul]
  · simp

theorem weight_vanishes_on_support {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {j : Fin n} (hj : j ∈ S) : rational_coordinate_functional L j x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [((Fact.out : DiagonalVanishingSet L S).iff j).1 hj i hi]; simp
  · rw [hx i hi, zero_mul]

theorem coordinate_functional_single {i : Fin n} (j : Fin n) : rational_coordinate_functional L j (Pi.single i 1) = L.c i j j := by
  simp [rational_coordinate_functional, Pi.single_apply]

def rational_lie_subalgebra : LieSubalgebra ℚ (integral_lie_carrier L) where
  carrier := {x | ∀ j ∉ S, (x : Fin n → ℚ) j = 0}
  add_mem' {x y} hx hy j hj := by
    show (x : Fin n → ℚ) j + (y : Fin n → ℚ) j = 0
    rw [hx j hj, hy j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' a x hx j hj := by
    show a * (x : Fin n → ℚ) j = 0
    rw [hx j hj, mul_zero]
  lie_mem' {x y} hx hy j hj := by
    have e := congrFun (adjoint_diagonal_of_supported L S x y hx) j
    refine e.trans ?_
    show rational_coordinate_functional L j x * (y : Fin n → ℚ) j = 0
    rw [hy j hj, mul_zero]

theorem mem_rational_lie_subalgebra_iff (x : integral_lie_carrier L) : x ∈ rational_lie_subalgebra L S ↔ ∀ j ∉ S, (x : Fin n → ℚ) j = 0 := Iff.rfl

theorem basis_mem_rational_lie_subalgebra {i : Fin n} (hi : i ∈ S) : rational_coordinate_basis L i ∈ rational_lie_subalgebra L S := by
  intro j hj
  rw [rational_basis_eq_single, Pi.single_apply, if_neg (fun h : j = i => hj (by rw [h]; exact hi))]

theorem lie_eq_zero_of_mem_subalgebra (x y : integral_lie_carrier L) (hx : x ∈ rational_lie_subalgebra L S) (hy : y ∈ rational_lie_subalgebra L S) : ⁅x, y⁆ = 0 := by
  show (ad L ℚ x *ᵥ (y : Fin n → ℚ) : Fin n → ℚ) = 0
  funext j
  have e := congrFun (adjoint_diagonal_of_supported L S x y hx) j
  refine e.trans ?_
  show rational_coordinate_functional L j x * (y : Fin n → ℚ) j = 0
  by_cases hj : j ∈ S
  · rw [weight_vanishes_on_support L S hx hj, zero_mul]
  · rw [hy j hj, mul_zero]

instance rational_lie_subalgebra_abelian : IsLieAbelian (rational_lie_subalgebra L S) := by
  constructor
  intro x y
  apply Subtype.ext
  exact lie_eq_zero_of_mem_subalgebra L S x y x.2 y.2

instance rational_lie_subalgebra_cartan : (rational_lie_subalgebra L S).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    intro j hj
    have eva_108 : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : DiagonalVanishingSet L S).iff j).2 h)
    push_neg at eva_108
    obtain ⟨i, hi, hc⟩ := eva_108
    have hm := basis_mem_rational_lie_subalgebra L S hi
    have h1 : ⁅rational_coordinate_basis L i, x⁆ ∈ rational_lie_subalgebra L S := by
      first
        | exact hx _ hm
        | (rw [← lie_skew]; exact neg_mem (hx _ hm))
    have h2 : (ad L ℚ (rational_coordinate_basis L i) *ᵥ (x : Fin n → ℚ)) j = 0 := h1 j hj
    have e := congrFun (adjoint_diagonal_of_supported L S (rational_coordinate_basis L i) x hm) j
    have h3 : rational_coordinate_functional L j (rational_coordinate_basis L i) * (x : Fin n → ℚ) j = 0 := e.symm.trans h2
    have e2 : rational_coordinate_functional L j (rational_coordinate_basis L i) = L.c i j j := by rw [rational_basis_eq_single]; exact coordinate_functional_single L j
    rw [e2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hc)

theorem integral_lie_carrier_ext (u v : integral_lie_carrier L) (h : ∀ k, (u : Fin n → ℚ) k = (v : Fin n → ℚ) k) : u = v := funext h

theorem lie_action_coordinate (x : rational_lie_subalgebra L S) (v : integral_lie_carrier L) (k : Fin n) :
    (LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x v : Fin n → ℚ) k = rational_coordinate_functional L k (x : integral_lie_carrier L) * (v : Fin n → ℚ) k :=
  congrFun (adjoint_diagonal_of_supported L S (x : integral_lie_carrier L) v x.2) k

theorem sub_weight_smul_apply_basis_eq_zero (x : rational_lie_subalgebra L S) (j : Fin n) :
    (LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x - rational_coordinate_functional L j (x : integral_lie_carrier L) • 1) (rational_coordinate_basis L j) = 0 := by
  apply integral_lie_carrier_ext; intro k
  have e := lie_action_coordinate L S x (rational_coordinate_basis L j) k
  have e2 : ((LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x - rational_coordinate_functional L j (x : integral_lie_carrier L) • 1) (rational_coordinate_basis L j) : Fin n → ℚ) k =
      (LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x (rational_coordinate_basis L j) : Fin n → ℚ) k -
        rational_coordinate_functional L j (x : integral_lie_carrier L) * (rational_coordinate_basis L j : Fin n → ℚ) k := rfl
  rw [e2, e, rational_basis_eq_single]
  by_cases hk : k = j
  · subst hk; rw [sub_self]; rfl
  · simp [Pi.single_apply, hk]
    rfl

instance rational_lie_action_triangularizable : LieModule.IsTriangularizable ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) := by
  constructor
  intro x
  rw [eq_top_iff]
  intro v _
  rw [← (rational_coordinate_basis L).sum_repr v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.mem_iSup_of_mem (rational_coordinate_functional L j (x : integral_lie_carrier L)) ?_
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by rw [pow_one]; exact sub_weight_smul_apply_basis_eq_zero L S x j⟩

end
end finite_scale_index.growth_subalgebra

namespace finite_scale_index.growth_subalgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : IntegralLieBracket n) (S : Set (Fin n)) [Fact (DiagonalVanishingSet L S)]

theorem shifted_ad_pow_apply_coord (x : rational_lie_subalgebra L S) (c : ℚ) (j : Fin n) (k : ℕ) (v : integral_lie_carrier L) :
    (((LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x - c • 1) ^ k) v : Fin n → ℚ) j =
      (rational_coordinate_functional L j (x : integral_lie_carrier L) - c) ^ k * (v : Fin n → ℚ) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have e2 : ((LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x - c • 1)
        (((LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x - c • 1) ^ k) v) : Fin n → ℚ) j =
        (LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x
          (((LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x - c • 1) ^ k) v) : Fin n → ℚ) j -
        c * ((((LieModule.toEnd ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) x - c • 1) ^ k) v : integral_lie_carrier L) : Fin n → ℚ) j := rfl
    rw [e2, lie_action_coordinate, ih, pow_succ]
    ring

theorem weight_eq_coordinate (χ : rational_lie_subalgebra L S → ℚ) (v : integral_lie_carrier L) (wed_100 : v ∈ LieModule.genWeightSpace (integral_lie_carrier L) χ)
    (j : Fin n) (hj : (v : Fin n → ℚ) j ≠ 0) (x : rational_lie_subalgebra L S) : χ x = rational_coordinate_functional L j (x : integral_lie_carrier L) := by
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace _ _ _).1 wed_100 x
  have h := shifted_ad_pow_apply_coord L S x (χ x) j k v
  rw [hk] at h
  have h0 : (rational_coordinate_functional L j (x : integral_lie_carrier L) - χ x) ^ k * (v : Fin n → ℚ) j = 0 := h.symm
  by_contra eva_108
  exact (mul_ne_zero (pow_ne_zero k (sub_ne_zero.2 (Ne.symm eva_108))) hj) h0

end
end finite_scale_index.growth_subalgebra

namespace finite_scale_index.growth_subalgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : IntegralLieBracket n) (S : Set (Fin n)) [Fact (DiagonalVanishingSet L S)]

theorem coordinate_functional_restrict (j : Fin n) :
    rational_coordinate_basis L j ∈ LieModule.genWeightSpace (integral_lie_carrier L) (fun x : rational_lie_subalgebra L S => rational_coordinate_functional L j (x : integral_lie_carrier L)) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  exact ⟨1, by rw [pow_one]; exact sub_weight_smul_apply_basis_eq_zero L S x j⟩

theorem rational_coordinate_basis_ne_zero (j : Fin n) : rational_coordinate_basis L j ≠ 0 := (rational_coordinate_basis L).ne_zero j

def rational_lie_coordinate_weight (j : Fin n) : LieModule.Weight ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L) :=
  ⟨fun x => rational_coordinate_functional L j (x : integral_lie_carrier L), fun h => by
    have := coordinate_functional_restrict L S j
    rw [h, LieSubmodule.mem_bot] at this
    exact rational_coordinate_basis_ne_zero L j this⟩

theorem coordinate_weight_apply (j : Fin n) (x : rational_lie_subalgebra L S) : rational_lie_coordinate_weight L S j x = rational_coordinate_functional L j (x : integral_lie_carrier L) := rfl

theorem coordinate_weight_nonzero (j : Fin n) (hj : j ∉ S) : (rational_lie_coordinate_weight L S j).IsNonZero := by
  intro hz
  have eva_108 : ¬ ∀ i ∈ S, L.c i j j = 0 := fun h => hj (((Fact.out : DiagonalVanishingSet L S).iff j).2 h)
  push_neg at eva_108
  obtain ⟨i, hi, hc⟩ := eva_108
  have h1 := congrFun hz ⟨rational_coordinate_basis L i, basis_mem_rational_lie_subalgebra L S hi⟩
  have h2 : rational_coordinate_functional L j (rational_coordinate_basis L i) = 0 := h1
  have e : rational_coordinate_functional L j (rational_coordinate_basis L i) = L.c i j j := by rw [rational_basis_eq_single]; exact coordinate_functional_single L j
  rw [e] at h2
  exact hc (by exact_mod_cast h2)

theorem coordinate_weight_mem_root (j : Fin n) (hj : j ∉ S) : rational_lie_coordinate_weight L S j ∈ (rational_lie_subalgebra L S).root := by
  simpa [LieSubalgebra.root] using coordinate_weight_nonzero L S j hj

theorem exists_coordinate_of_nonzero_weight (ρ : LieModule.Weight ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L)) (hρ : ρ.IsNonZero) :
    ∃ j, j ∉ S ∧ ∀ x, ρ x = rational_coordinate_functional L j (x : integral_lie_carrier L) := by
  have hex : ∃ v ∈ LieModule.genWeightSpace (integral_lie_carrier L) ρ, v ≠ 0 := by
    by_contra h
    push_neg at h
    exact LieModule.Weight.genWeightSpace_ne_bot _ ρ ((LieSubmodule.eq_bot_iff _).2 h)
  obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := hex
  have : ∃ j, (v : Fin n → ℚ) j ≠ 0 := by
    by_contra h
    push_neg at h
    exact height_cons_one_le_sum (funext h)
  obtain ⟨j, hj⟩ := this
  have hx := weight_eq_coordinate L S ρ v wed_100 j hj
  refine ⟨j, fun h_mem_2158 => hρ ?_, hx⟩
  funext x
  rw [hx]
  exact weight_vanishes_on_support L S x.2 h_mem_2158

theorem coordinate_functional_injective [Fact ((scaled_mul_mem_filtration L ℚ).det ≠ 0)] (i j : Fin n) (hi : i ∉ S)
    (hij : ∀ x : rational_lie_subalgebra L S, rational_coordinate_functional L i (x : integral_lie_carrier L) = rational_coordinate_functional L j (x : integral_lie_carrier L)) : i = j := by
  have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (rational_lie_coordinate_weight L S i) (coordinate_weight_nonzero L S i hi)
  have m768693 : rational_coordinate_basis L i ∈ LieAlgebra.rootSpace (rational_lie_subalgebra L S) (rational_lie_coordinate_weight L S i) := coordinate_functional_restrict L S i
  have exists_uniform_theta_exponent : rational_coordinate_basis L j ∈ LieAlgebra.rootSpace (rational_lie_subalgebra L S) (rational_lie_coordinate_weight L S i) := by
    have := coordinate_functional_restrict L S j
    have e : (fun x : rational_lie_subalgebra L S => rational_coordinate_functional L j (x : integral_lie_carrier L)) = (rational_lie_coordinate_weight L S i : rational_lie_subalgebra L S → ℚ) :=
      funext fun x => (hij x).symm
    rw [e] at this
    exact this
  have nz : (⟨rational_coordinate_basis L i, m768693⟩ : LieAlgebra.rootSpace (rational_lie_subalgebra L S) (rational_lie_coordinate_weight L S i)) ≠ 0 := fun h =>
    rational_coordinate_basis_ne_zero L i (congrArg (fun w : LieAlgebra.rootSpace (rational_lie_subalgebra L S) (rational_lie_coordinate_weight L S i) => (w : integral_lie_carrier L)) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 h1 ⟨rational_coordinate_basis L j, exists_uniform_theta_exponent⟩
  have h3 : c * (rational_coordinate_basis L i : Fin n → ℚ) j = (rational_coordinate_basis L j : Fin n → ℚ) j :=
    congrArg (fun w : LieAlgebra.rootSpace (rational_lie_subalgebra L S) (rational_lie_coordinate_weight L S i) => ((w : integral_lie_carrier L) : Fin n → ℚ) j) hc
  rw [rational_basis_eq_single, rational_basis_eq_single] at h3
  by_contra eva_108
  simp [Pi.single_apply, Ne.symm eva_108] at h3

end
end finite_scale_index.growth_subalgebra

namespace finite_scale_index.growth_subalgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : IntegralLieBracket n) (S : Set (Fin n)) [Fact (DiagonalVanishingSet L S)] [Fact ((scaled_mul_mem_filtration L ℚ).det ≠ 0)]

abbrev ideal_span := LieAlgebra.IsKilling.rootSystem (rational_lie_subalgebra L S)

variable (b : (ideal_span L S).Base)

theorem linear_independent_simple_roots : LinearIndependent ℚ (fun i : b.support => (ideal_span L S).root i) := b.linearIndepOn_root

theorem weight_linear_eq_zero_of_not_nonzero (χ : LieModule.Weight ℚ (rational_lie_subalgebra L S) (integral_lie_carrier L)) (hχ : ¬ χ.IsNonZero) :
    χ.toLinear = 0 :=
  LinearMap.ext fun x => by
    rw [LieModule.Weight.toLinear_apply]
    exact congrFun (not_not.1 hχ) x

theorem simple_roots_span_top : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : b.support => (ideal_span L S).root i)) := by
  rw [← LieAlgebra.IsKilling.span_weight_eq_top (H := rational_lie_subalgebra L S), Submodule.span_le]
  rintro _ ⟨χ, rfl⟩
  have nonvanishing_on_closed_ball_of_frequently : ∀ φ ∈ AddSubmonoid.closure ((ideal_span L S).root '' ↑b.support),
      φ ∈ Submodule.span ℚ (Set.range (fun i : b.support => (ideal_span L S).root i)) := by
    intro φ hφ
    refine (AddSubmonoid.closure_le (S := (Submodule.span ℚ
      (Set.range (fun i : b.support => (ideal_span L S).root i))).toAddSubmonoid)).2 ?_ hφ
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  by_cases hχ : χ.IsNonZero
  · have hm : χ ∈ (rational_lie_subalgebra L S).root := by simpa [LieSubalgebra.root] using hχ
    have e : (ideal_span L S).root ⟨χ, hm⟩ = χ.toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨χ, hm⟩ with h | h
    · rw [e] at h; exact nonvanishing_on_closed_ball_of_frequently _ h
    · rw [e] at h
      have := Submodule.neg_mem _ (nonvanishing_on_closed_ball_of_frequently _ h)
      rwa [neg_neg] at this
  · rw [SetLike.mem_coe, weight_linear_eq_zero_of_not_nonzero L S χ hχ]
    exact Submodule.zero_mem _

def rational_dual_root_basis : Module.Basis b.support ℚ (Module.Dual ℚ (rational_lie_subalgebra L S)) :=
  Module.Basis.mk (linear_independent_simple_roots L S b) (simple_roots_span_top L S b)

theorem simple_root_basis_apply (i : b.support) : rational_dual_root_basis L S b i = (ideal_span L S).root i :=
  Module.Basis.mk_apply _ _ _

theorem exists_nat_repr_of_mem_root_closure (φ : Module.Dual ℚ (rational_lie_subalgebra L S)) (hφ : φ ∈ AddSubmonoid.closure ((ideal_span L S).root '' ↑b.support))
    (k : b.support) : ∃ m : ℕ, (rational_dual_root_basis L S b).repr φ k = m := by
  classical
  induction hφ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [← simple_root_basis_apply L S b ⟨i, hi⟩, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, Finsupp.add_apply, ha, hc]; push_cast; ring⟩

theorem coordinate_weight_repr_same_sign (j : Fin n) :
    (∀ k, ∃ m : ℕ, (rational_dual_root_basis L S b).repr (rational_lie_coordinate_weight L S j).toLinear k = m) ∨
      (∀ k, ∃ m : ℕ, (rational_dual_root_basis L S b).repr (rational_lie_coordinate_weight L S j).toLinear k = -m) := by
  by_cases hj : j ∈ S
  · have h0 : (rational_lie_coordinate_weight L S j).toLinear = 0 := LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact weight_vanishes_on_support L S x.2 hj
    left
    intro k
    exact ⟨0, by rw [h0]; simp⟩
  · have e : (ideal_span L S).root ⟨rational_lie_coordinate_weight L S j, coordinate_weight_mem_root L S j hj⟩ = (rational_lie_coordinate_weight L S j).toLinear := rfl
    rcases b.root_mem_or_neg_mem ⟨rational_lie_coordinate_weight L S j, coordinate_weight_mem_root L S j hj⟩ with h | h
    · rw [e] at h
      exact Or.inl (exists_nat_repr_of_mem_root_closure L S b _ h)
    · rw [e] at h
      right
      intro k
      obtain ⟨m, hm⟩ := exists_nat_repr_of_mem_root_closure L S b _ h k
      refine ⟨m, ?_⟩
      rw [map_neg, Finsupp.neg_apply] at hm
      linarith

end
end finite_scale_index.growth_subalgebra

namespace finite_scale_index.growth_subalgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : IntegralLieBracket n) (S : Set (Fin n)) [Fact (DiagonalVanishingSet L S)]

theorem diagonal_structure_constant_add {m : Fin n} (hm : m ∈ S) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    L.c m k k = L.c m i i + L.c m j j := by
  have hd := (Fact.out : DiagonalVanishingSet L S).diag m hm
  have hj : (L.c m * L.c i - L.c i * L.c m) k j = (∑ p, L.c m p i • L.c p) k j := by rw [L.jac m i]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply] at hj
  simp only [Matrix.smul_apply, smul_eq_mul] at hj
  have e1 : ∑ p, L.c m k p * L.c i p j = L.c m k k * L.c i k j :=
    Finset.sum_eq_single k (fun p _ hp => by rw [hd (Ne.symm hp), zero_mul]) (by simp)
  have e2 : ∑ p, L.c i k p * L.c m p j = L.c i k j * L.c m j j :=
    Finset.sum_eq_single j (fun p _ hp => by rw [hd hp, mul_zero]) (by simp)
  have spe_100 : ∑ p, L.c m p i * L.c p k j = L.c m i i * L.c i k j :=
    Finset.sum_eq_single i (fun p _ hp => by rw [hd hp, zero_mul]) (by simp)
  rw [e1, e2, spe_100] at hj
  have h2 : L.c i k j * (L.c m k k - L.c m j j - L.c m i i) = 0 := by linear_combination hj
  have h3 := (mul_eq_zero.1 h2).resolve_left h
  linarith

theorem coordinate_functional_add_of_bracket {x : Fin n → ℚ} (hx : ∀ j ∉ S, x j = 0) {i j k : Fin n} (h : L.c i k j ≠ 0) :
    rational_coordinate_functional L k x = rational_coordinate_functional L i x + rational_coordinate_functional L j x := by
  simp only [rational_coordinate_functional, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ∈ S
  · rw [diagonal_structure_constant_add L S hm h]; push_cast; ring
  · rw [hx m hm]; ring

def subalgebra_coordinate_equiv [DecidablePred (· ∈ S)] : rational_lie_subalgebra L S ≃ₗ[ℚ] ({i // i ∈ S} → ℚ) where
  toFun h i := ((h : integral_lie_carrier L) : Fin n → ℚ) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0 : Fin n → ℚ), fun j hj => by
    show (if hj : j ∈ S then v ⟨j, hj⟩ else 0) = 0
    rw [dif_neg hj]⟩
  left_inv h := by
    apply Subtype.ext
    apply integral_lie_carrier_ext
    intro j
    show (if hj : j ∈ S then ((h : integral_lie_carrier L) : Fin n → ℚ) j else 0) = ((h : integral_lie_carrier L) : Fin n → ℚ) j
    split_ifs with hj
    · rfl
    · exact (h.2 j hj).symm
  right_inv v := by
    funext i
    show (if hj : i.1 ∈ S then v ⟨i.1, hj⟩ else 0) = v i
    rw [dif_pos i.2]

theorem finrank_subalgebra_eq_card [DecidablePred (· ∈ S)] :
    Module.finrank ℚ (rational_lie_subalgebra L S) = (Finset.univ.filter (· ∈ S)).card := by
  rw [(subalgebra_coordinate_equiv L S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end
end finite_scale_index.growth_subalgebra

namespace finite_scale_index.growth_subalgebra
open Matrix
noncomputable section
variable {n : ℕ} (L : IntegralLieBracket n) (S : Set (Fin n)) [Fact (DiagonalVanishingSet L S)] [Fact ((scaled_mul_mem_filtration L ℚ).det ≠ 0)]
  (b : (ideal_span L S).Base)

def support_card : ℕ := Fintype.card b.support

def fin_equiv_root_support : Fin (support_card L S b) ≃ b.support := (Fintype.equivFin b.support).symm

def integer_coordinate_entry (j : Fin n) (k : Fin (support_card L S b)) : ℤ :=
  ⌊(rational_dual_root_basis L S b).repr (rational_lie_coordinate_weight L S j).toLinear (fin_equiv_root_support L S b k)⌋

theorem weight_coordinate_eq_basis_repr (j : Fin n) (k : Fin (support_card L S b)) :
    (integer_coordinate_entry L S b j k : ℚ) = (rational_dual_root_basis L S b).repr (rational_lie_coordinate_weight L S j).toLinear (fin_equiv_root_support L S b k) := by
  rcases coordinate_weight_repr_same_sign L S b j with h | h
  · obtain ⟨m, hm⟩ := h (fin_equiv_root_support L S b k)
    rw [integer_coordinate_entry, hm]
    simp
  · obtain ⟨m, hm⟩ := h (fin_equiv_root_support L S b k)
    have e : (-(m : ℚ)) = ((-(m : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [integer_coordinate_entry, hm, e, Int.floor_intCast]

theorem coordinate_weights_eq_of_index_eq (i j : Fin n) (h : integer_coordinate_entry L S b i = integer_coordinate_entry L S b j) :
    (rational_lie_coordinate_weight L S i).toLinear = (rational_lie_coordinate_weight L S j).toLinear := by
  apply (rational_dual_root_basis L S b).repr.injective
  ext k
  obtain ⟨k', rfl⟩ := (fin_equiv_root_support L S b).surjective k
  rw [← weight_coordinate_eq_basis_repr, ← weight_coordinate_eq_basis_repr, h]

theorem coordinate_weight_zero_iff_mem (j : Fin n) : (rational_lie_coordinate_weight L S j).toLinear = 0 ↔ j ∈ S := by
  constructor
  · intro h
    refine ((Fact.out : DiagonalVanishingSet L S).iff j).2 fun m hm => ?_
    have h1 := LinearMap.congr_fun h ⟨rational_coordinate_basis L m, basis_mem_rational_lie_subalgebra L S hm⟩
    rw [LieModule.Weight.toLinear_apply] at h1
    have h2 : rational_coordinate_functional L j (rational_coordinate_basis L m) = 0 := h1
    have e : rational_coordinate_functional L j (rational_coordinate_basis L m) = L.c m j j := by rw [rational_basis_eq_single]; exact coordinate_functional_single L j
    rw [e] at h2
    exact_mod_cast h2
  · intro hj
    exact LinearMap.ext fun x => by
      rw [LieModule.Weight.toLinear_apply]
      exact weight_vanishes_on_support L S x.2 hj

theorem coordinate_index_eq_zero_iff (j : Fin n) : integer_coordinate_entry L S b j = 0 ↔ j ∈ S := by
  rw [← coordinate_weight_zero_iff_mem L S j]
  constructor
  · intro h
    apply (rational_dual_root_basis L S b).repr.injective
    ext k
    obtain ⟨k', rfl⟩ := (fin_equiv_root_support L S b).surjective k
    rw [← weight_coordinate_eq_basis_repr, h]
    simp
  · intro h
    funext k
    have := weight_coordinate_eq_basis_repr L S b j k
    rw [h, map_zero, Finsupp.zero_apply] at this
    rw [Pi.zero_apply]
    exact_mod_cast this

def weighted_lie_basis_of_support : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n (support_card L S b) where
  L := L
  wt := integer_coordinate_entry L S b
  transfer_invariant_valuation_predicate i j k h := by
    funext k'
    have e : (rational_lie_coordinate_weight L S k).toLinear = (rational_lie_coordinate_weight L S i).toLinear + (rational_lie_coordinate_weight L S j).toLinear :=
      LinearMap.ext fun x => by
        rw [LinearMap.add_apply, LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply,
          LieModule.Weight.toLinear_apply]
        exact coordinate_functional_add_of_bracket L S x.2 h
    have := weight_coordinate_eq_basis_repr L S b k k'
    rw [e, map_add, Finsupp.add_apply, ← weight_coordinate_eq_basis_repr, ← weight_coordinate_eq_basis_repr] at this
    rw [Pi.add_apply]
    exact_mod_cast this
  one i j h eva_108 := by
    have hi : i ∉ S := fun hi => eva_108 ((coordinate_index_eq_zero_iff L S b i).2 hi)
    refine coordinate_functional_injective L S i j hi fun x => ?_
    have := LinearMap.congr_fun (coordinate_weights_eq_of_index_eq L S b i j h) x
    rw [LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply] at this
    exact this
  is_cartan_of_double_bracket i j h := by
    have hi : i ∈ S := (coordinate_index_eq_zero_iff L S b i).1 h
    have hd := (Fact.out : DiagonalVanishingSet L S).diag i hi
    rw [Submodule.mem_span_singleton]
    refine ⟨L.c i j j, ?_⟩
    funext a
    rw [ad_single_eq_structure_matrix_2]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Pi.single_apply, Matrix.map_apply, Int.cast_id]
    by_cases ha : a = j
    · subst ha; simp
    · simp [ha, hd ha]

theorem standard_of_diagonal_or_cube_zero (hc : ∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) : Std (weighted_lie_basis_of_support L S b) where
  scaled_mul_mem_filtration := (Fact.out : (scaled_mul_mem_filtration L ℚ).det ≠ 0)
  mem_of_coordinate_extension i hi := by
    have e : ad (weighted_lie_basis_of_support L S b).L ℤ (Pi.single i 1) = L.c i := by
      show ad L ℤ (Pi.single i 1) = L.c i
      rw [ad_single_eq_structure_matrix_2]
      ext a c
      simp
    rw [e]
    rcases hc i with hd | h3
    · have h0 : L.c i = 0 := by
        ext a c
        rw [Matrix.zero_apply]
        by_cases hac : a = c
        · subst hac
          by_contra eva_108
          apply hi
          have hg := (weighted_lie_basis_of_support L S b).transfer_invariant_valuation_predicate i a a eva_108
          funext k
          have := congrFun hg k
          rw [Pi.add_apply] at this
          rw [Pi.zero_apply]
          linarith
        · exact hd hac
      rw [h0]
      simp
    · exact h3
  base := by
    classical
    refine ⟨fun k => ?_, fun i => ?_⟩
    · set ρ := fin_equiv_root_support L S b k with hρ
      have hnz : (ρ.1.1).IsNonZero := (Finset.mem_filter.1 ρ.1.2).2
      obtain ⟨j, _, hj⟩ := exists_coordinate_of_nonzero_weight L S ρ.1.1 hnz
      refine ⟨j, ?_⟩
      have e : (rational_lie_coordinate_weight L S j).toLinear = rational_dual_root_basis L S b ρ := by
        rw [simple_root_basis_apply]
        exact LinearMap.ext fun x => by
          rw [LieModule.Weight.toLinear_apply]
          exact (hj x).symm
      funext k'
      have := weight_coordinate_eq_basis_repr L S b j k'
      rw [e, Module.Basis.repr_self, Finsupp.single_apply] at this
      show integer_coordinate_entry L S b j k' = (Pi.single k (1 : ℤ) : Fin (support_card L S b) → ℤ) k'
      rw [Pi.single_apply]
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl] at this
        rw [if_pos rfl]
        exact_mod_cast this
      · rw [if_neg (fun h => hk ((fin_equiv_root_support L S b).injective h).symm)] at this
        rw [if_neg hk]
        exact_mod_cast this
    · rcases coordinate_weight_repr_same_sign L S b i with h | h
      · left
        intro k
        obtain ⟨m, hm⟩ := h (fin_equiv_root_support L S b k)
        have h2 : (integer_coordinate_entry L S b i k : ℚ) = m := (weight_coordinate_eq_basis_repr L S b i k).trans hm
        have h3 : (0 : ℚ) ≤ integer_coordinate_entry L S b i k := h2 ▸ Nat.cast_nonneg m
        show (0 : ℤ) ≤ integer_coordinate_entry L S b i k
        exact_mod_cast h3
      · right
        intro k
        obtain ⟨m, hm⟩ := h (fin_equiv_root_support L S b k)
        have h2 : (integer_coordinate_entry L S b i k : ℚ) = -m := (weight_coordinate_eq_basis_repr L S b i k).trans hm
        have h3 : (integer_coordinate_entry L S b i k : ℚ) ≤ 0 := by rw [h2]; exact neg_nonpos.2 (Nat.cast_nonneg m)
        show integer_coordinate_entry L S b i k ≤ (0 : ℤ)
        exact_mod_cast h3
  rank := by
    classical
    have hcard : ∀ (p : Fin n → Prop) [DecidablePred p], (∀ i, p i ↔ i ∈ S) →
        (Finset.univ.filter p).card = support_card L S b := by
      intro p _ hp
      rw [Finset.filter_congr (q := (· ∈ S)) (fun i _ => hp i), ← finrank_subalgebra_eq_card L S,
        ← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (rational_dual_root_basis L S b)]
      rfl
    exact hcard _ (coordinate_index_eq_zero_iff L S b)

end

theorem valuation_polynomial_condition_17 : standard_weighted_lie_basis_of_spectral_condition := by
  intro n L hS hk hc
  obtain ⟨S, hdiag, hiff⟩ := hS
  haveI : Fact (DiagonalVanishingSet L S) := ⟨⟨hdiag, hiff⟩⟩
  haveI : Fact ((scaled_mul_mem_filtration L ℚ).det ≠ 0) := ⟨hk⟩
  obtain ⟨b⟩ := RootPairing.nonempty_base (ideal_span L S)
  exact ⟨support_card L S b, weighted_lie_basis_of_support L S b, rfl, standard_of_diagonal_or_cube_zero L S b hc⟩

end finite_scale_index.growth_subalgebra
