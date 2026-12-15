import Mathlib.Data.Rat.Star
import P.ExistsPreimageOfAlgebraic_M84228
import P.NormalizedLogHeightComp_M44166
import P.FormallyEtaleDerivationExtension_M22665
import P.RealPairingSmulLeft_M65588
import P.GeometricDifferentialAdd_M41187

section

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : padic_galois_group} [NumberField M] {E : ℚ →
    rational_alg_closure} {θ : matrix_parameter_space n → rational_alg_closure}
  {Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)} {e : rational_alg_closure →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (matrix_parameter_space n)} {R : Finset (matrix_parameter_space n)} {F : period_coordinate_space n → ℂ}

theorem phase_double_eq_one_iff_integer (t : ℚ) : complex_phase (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [complex_phase, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def matrix_bilinear_form (n : Type) [Fintype n] : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ matrix_parameter_pairing (fun _ _ _ => by simp [matrix_parameter_pairing]; ring) (fun _ _ _ => by
    simp [matrix_parameter_pairing]; ring)
    (fun _ _ _ => by simp [matrix_parameter_pairing]; ring) (fun _ _ _ => by simp [matrix_parameter_pairing]; ring)

omit [DecidableEq n] in
theorem matrix_pairing_eq (a b : matrix_parameter_space n) : matrix_parameter_pairing a b = matrix_bilinear_form n a b := rfl

theorem mem_prime_lattice_of_integral_pairing {a : matrix_parameter_space n} (h : ∀ b ∈ prime_matrix_lattice n,
    ∃ z : ℤ, matrix_parameter_pairing a b = z) : a ∈ prime_matrix_lattice n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine mem_prime_matrix_lattice_iff_1.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [matrix_parameter_pairing] using h (0, Pi.single i 1) (mem_prime_matrix_lattice_iff_1.2 ⟨fun _ =>
      ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ :=
      h (Pi.single i 1, 0) (mem_prime_matrix_lattice_iff_1.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [matrix_parameter_pairing, neg_eq_iff_eq_neg] using hz⟩

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : padic_galois_group} [NumberField M] {E : ℚ →
    rational_alg_closure} {θ : matrix_parameter_space n → rational_alg_closure}
  {Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)} {e : rational_alg_closure →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (matrix_parameter_space n)} {R : Finset (matrix_parameter_space n)} {F : period_coordinate_space n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure LatticeSymplecticPairs (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  eva_110 : ∀ i j, β (u i) (u j) = 0
  elliptic_quotient_parameter : ∀ i j, β (v i) (v j) = 0
  unflatten_column : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem LatticeSymplecticPairs.integral_extension_map (h_arg_12195 : ∀ x y,
    β x y = -β y x) (G : LatticeSymplecticPairs β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.elliptic_quotient_parameter, G.unflatten_column] using congrArg (fun x => β x (v i)) ha
  · simpa [G.eva_110, G.unflatten_column] using congrArg (β (u i)) ha

theorem LatticeSymplecticPairs.symplectic_lattice_remainder_nonzero (alt : ∀ x y, β x y = -β y x) (nd : ∀ x,
    (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : LatticeSymplecticPairs β Λ u v) {w : W}
      (hΛ : w ∈ Λ)
    (hw : bilinear_frame_operator β u v w ≠ 0) :
      ∃ u' v' : Option κ → W, LatticeSymplecticPairs β Λ u' v' := by
  have valuation_eq_one_iff_mem_and_inv : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.unflatten_column]; split_ifs <;> simp
  have ske_100 : ∀ w j, β (bilinear_frame_operator β u v w) (u j) = 0 ∧
    β (bilinear_frame_operator β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [bilinear_frame_operator, LinearMap.sum_apply, G.eva_110, G.elliptic_quotient_parameter, G.unflatten_column, valuation_eq_one_iff_mem_and_inv]
  have cont_diff_at_smul_fderiv_apply : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, bilinear_frame_operator β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => cont_diff_at_smul_fderiv_apply hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => cont_diff_at_smul_fderiv_apply hw (G.mem i).1 (G.mem i).2))
  have hx := ske_100 w
  have hx' := mem w hΛ
  generalize bilinear_frame_operator β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := ske_100 y
  have a : β x (bilinear_frame_operator β u v y) = d := by simp [bilinear_frame_operator, hx, y2]
  have hy' := mem y mixed_anticommutator_eq_scaled_delta
  generalize bilinear_frame_operator β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have ope_100 : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, ope_100 hx, G.eva_110]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, ope_100 hy, G.elliptic_quotient_parameter]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, ope_100 hy, G.unflatten_column]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem exists_lattice_symplectic_pairs [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      LatticeSymplecticPairs β Λ u v ∧ ∀ w ∈ Λ, bilinear_frame_operator β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      LatticeSymplecticPairs β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.symplectic_lattice_remainder_nonzero alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.integral_extension_map alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def matrix_parameter_basis (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (matrix_parameter_space n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def matrix_bilinear_form_1 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (matrix_parameter_space n) :=
  LinearMap.mk₂ ℚ matrix_parameter_pairing (fun _ _ _ => by simp [matrix_parameter_pairing]; ring) (fun _ _ _ => by
    simp [matrix_parameter_pairing]; ring)
    (fun _ _ _ => by simp [matrix_parameter_pairing]; ring) fun _ _ _ => by simp [matrix_parameter_pairing]; ring

omit [DecidableEq n] in
theorem parameter_basis_repr (a : matrix_parameter_space n) :
    ∀ i, (matrix_parameter_basis n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [matrix_parameter_basis]

theorem pairing_parameter_basis (a : matrix_parameter_space n) (i : n) :
    matrix_parameter_pairing a (matrix_parameter_basis n (.inr i)) = a.1 i ∧
      matrix_parameter_pairing a (matrix_parameter_basis n (.inl i)) = -a.2 i := by
  simp [matrix_parameter_basis, matrix_parameter_pairing, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem matrix_pairing_skew_1 (a b : matrix_parameter_space n) :
    matrix_bilinear_form_1 n a b = -matrix_bilinear_form_1 n b a := by
  simp [matrix_bilinear_form_1, matrix_parameter_pairing, dotProduct_comm]

omit [DecidableEq n] in
theorem mem_prime_lattice_iff {a : matrix_parameter_space n} :
    a ∈ prime_matrix_lattice n ↔ ∀ i, ∃ z : ℤ, (matrix_parameter_basis n).repr a i = z := by
  simp [prime_matrix_lattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    parameter_basis_repr,
    eq_comm]

theorem standard_vector_mem_prime_matrix_lattice (i) : matrix_parameter_basis n i ∈ prime_matrix_lattice n :=
    mem_prime_lattice_iff.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem lattice_pairing_integral {a b : matrix_parameter_space n}
    (ha : a ∈ prime_matrix_lattice n) (hb : b ∈ prime_matrix_lattice n) : ∃ z : ℤ, matrix_parameter_pairing a b = z := by
  choose x hx using mem_prime_lattice_iff.1 ha
  choose y hy using mem_prime_lattice_iff.1 hb
  simp only [parameter_basis_repr] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [matrix_parameter_pairing, dotProduct, ← hx, ← hy]

theorem eq_zero_of_basis_pairings_zero {ι : Type} (v : Module.Basis ι ℚ (matrix_parameter_space n))
    {a : matrix_parameter_space n} (h : ∀ i, matrix_parameter_pairing (v i) a = 0) :
    a = 0 := by
  have : (matrix_bilinear_form_1 n).flip a = 0 := v.ext h
  have k := fun i => (matrix_pairing_skew_1 a (matrix_parameter_basis n i)).trans
    (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (pairing_parameter_basis a i).1.symm.trans
    ((k _).trans neg_zero))
    (funext fun i =>
      neg_eq_zero.1 ((pairing_parameter_basis a i).2.symm.trans ((k _).trans neg_zero)))

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : padic_galois_group} [NumberField M]
  {E : ℚ → rational_alg_closure} {θ : matrix_parameter_space n → rational_alg_closure} {Φ : number_field_extension_data_1 M →* AddMonoid.End
    (matrix_parameter_space n ⧸ prime_matrix_lattice n)} {θ' : matrix_parameter_space n' → rational_alg_closure}
  {Φ' : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n' ⧸ prime_matrix_lattice n')} {e : rational_alg_closure →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem matrix_pairing_skew_3 (a b : matrix_parameter_space n) :
    matrix_parameter_pairing a b = -matrix_parameter_pairing b a := by simp [matrix_parameter_pairing, dotProduct_comm]

theorem matrix_pairing_integrality_duality {l : ℕ} (analytic_at_of_local_condition : l ≠ 0) {Q : AddSubgroup (matrix_parameter_space n)}
    (h : prime_matrix_lattice n ≤ Q) {x : matrix_parameter_space n}
    (hx : l • x ∈ prime_matrix_lattice n) (k : ∀ b ∈ prime_matrix_lattice n,
      (∀ y ∈ Q, l • y ∈ prime_matrix_lattice n → ∃ z : ℤ, matrix_parameter_pairing b y = z) →
      ∃ z : ℤ, matrix_parameter_pairing x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : matrix_parameter_space n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 analytic_at_of_local_condition
  have key : ∀ y : matrix_parameter_space n, l • y ∈ prime_matrix_lattice n →
    (f y = 0 ↔ ∃ z : ℤ, matrix_parameter_pairing y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_prime_matrix_lattice_iff_1.1 hy
    choose u hu using h1
    choose v wed_100 using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace wed_100 : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (wed_100 i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : matrix_parameter_space n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : matrix_parameter_space n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← wed_100] <;>
        field_simp
    have e' : matrix_parameter_pairing y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [matrix_parameter_pairing, dotProduct, ← hu, ← wed_100, mul_assoc, mul_left_comm]
    have : f y = (matrix_parameter_pairing y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ prime_matrix_lattice n → ∃ z : ℤ, matrix_parameter_pairing (-(l • t), l • s) y = z :=
    fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [matrix_pairing_skew_3, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (mem_prime_lattice_of_integral_pairing fun y a =>
    q y (h a) (nsmul_mem a l)) q))

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end

section

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.arithmetic_error_bound
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : padic_galois_group} [NumberField M] {e : integral_ring →+* ℂ} {ε : ℚ →
    integral_ring}

structure AlgebraicThetaData (M : padic_galois_group) (e : integral_ring →+* ℂ) (ε : ℚ →
    integral_ring) (n : Type) [Fintype n] [DecidableEq n] where
  θ : matrix_parameter_space n → integral_ring
  Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)
  Ω : Matrix n n ℂ
  c : ℂ
  measure_estimate_of_continuous_graph : AlgebraicPeriodLaws ε θ Φ
  dyadic_quadratic_valuation_bound : ComplexThetaRealization e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem geometric_differential_rat_smul (t : ℚ) (a : matrix_parameter_space n) :
    geometric_differential (t • a) = (t : ℝ) • geometric_differential a := by ext <;> simp [geometric_differential]

structure SelfDualPeriodLattice (Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n))
    (l : ℕ) (L : AddSubgroup (matrix_parameter_space n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, matrix_parameter_pairing a b = z
  le : ∀ a ∈ L, l • a ∈ prime_matrix_lattice n
  trace_span_of_paired_scalars : ∀ g (a a' : matrix_parameter_space n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end

section
open ExplicitBounds_1.torsion_conjecture
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

theorem exists_algebraic_phase_lift (e : rational_alg_closure →+* ℂ) :
    ∃ E : ℚ → rational_alg_closure, ∀ t, e (E t) = complex_phase t := by
  choose E hE using fun t : ℚ => exists_preimage_of_algebraic_1 e (complex_phase_is_algebraic t)
  exact ⟨E, hE⟩

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open ExplicitBounds_1.torsion_conjecture
open Module Matrix
open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : padic_galois_group} [NumberField M] {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure}

theorem identity_pairing_compatible : matrix_parameter_map_compatible Ω Ω (LinearMap.id : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n) :=
  ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem matrix_parameter_map_comp {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    {φ : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n'}
    {ψ : matrix_parameter_space n' →ₗ[ℚ] matrix_parameter_space m} (k : matrix_parameter_map_compatible Ω Ω' φ)
      (k' : matrix_parameter_map_compatible Ω' W ψ) : matrix_parameter_map_compatible Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def sigma_matrix_inclusion (i : ι) : matrix_parameter_space (m i) →ₗ[ℚ] matrix_parameter_space (Σ i, m i) where
  toFun a := sigma_matrix_parameter (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

theorem project_block_inclusion (i j : ι) (a : matrix_parameter_space (m j)) :
    sigma_block_projection i (sigma_matrix_inclusion j a) = Pi.single (M := fun i => matrix_parameter_space (m i)) j a i :=
  rfl

theorem block_projection_compatible (i : ι) :
    matrix_parameter_map_compatible (blockDiagonal' W) (W i) (sigma_block_projection i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (period_vector_block_diagonal (geometric_differential a) i).symm⟩

theorem matrix_parameter_compatible_block_inclusion (i : ι) :
    matrix_parameter_map_compatible (W i) (blockDiagonal' W) (sigma_matrix_inclusion i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i),
      fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (period_vector_block_diagonal (Ω := W) (geometric_differential (sigma_matrix_inclusion i a)) j) x).trans
      ?_
    exact congrFun (Pi.apply_single (fun j => period_quotient_hom (W j)) (fun _ => map_zero _) i a j) x⟩

theorem sigma_block_projection_map (y : ∀ i, matrix_parameter_space (m i) →ₗ[ℚ] matrix_parameter_space (m i)) (i a) :
    sigma_block_projection i (block_diagonal_linear_map y a) = y i (sigma_block_projection i a) := rfl

end

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.arithmetic_error_bound
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : padic_galois_group} [NumberField M] {e : integral_ring →+* ℂ} {ε : ℚ →
    integral_ring}

theorem SelfDualPeriodLattice.nsmul_mem_of_mem_kernel {Φ : number_field_extension_data_1 M →* AddMonoid.End
    (matrix_parameter_space n ⧸ prime_matrix_lattice n)} {l : ℕ} {L : AddSubgroup (matrix_parameter_space n)}
    (h : SelfDualPeriodLattice Φ l L) {a : matrix_parameter_space n} (ha : a ∈ prime_matrix_lattice n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := lattice_pairing_integral ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change matrix_bilinear_form_1 n _ _ = matrix_bilinear_form_1 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem SelfDualPeriodLattice.exists_isometry_of_self_dual_lattice {Φ : number_field_extension_data_1 M →* AddMonoid.End
    (matrix_parameter_space n ⧸ prime_matrix_lattice n)} {l : ℕ} {L : AddSubgroup (matrix_parameter_space n)}
    (h : SelfDualPeriodLattice Φ l L) : ∃ T : matrix_parameter_space n ≃ₗ[ℚ] matrix_parameter_space n,
      (∀ a b, matrix_parameter_pairing (T a) (T b) = matrix_parameter_pairing a b) ∧ ∀ a, T a ∈ L ↔
        a ∈ prime_matrix_lattice n := by
  have hl := h.ne
  have analytic_at_of_local_condition : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ prime_matrix_lattice n, l • a ∈ L := fun _ => h.nsmul_mem_of_mem_kernel
  obtain ⟨κ, _, _, u, v, G, hG⟩ :=
    exists_lattice_symplectic_pairs (β := matrix_bilinear_form_1 n) (Λ := L) matrix_pairing_skew_1
    (fun x hx =>
    eq_zero_of_basis_pairings_zero (matrix_parameter_basis n) fun i => by
      have := hx _ (m _ (standard_vector_mem_prime_matrix_lattice i))
      rw [map_nsmul, matrix_pairing_skew_1] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (matrix_parameter_basis n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ analytic_at_of_local_condition, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (standard_vector_mem_prime_matrix_lattice i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.integral_extension_map matrix_pairing_skew_1) sp
  have c := Fintype.card_congr ((matrix_parameter_basis n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (matrix_parameter_basis n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (matrix_parameter_basis n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (matrix_parameter_basis n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (matrix_bilinear_form_1 n).comp T T = matrix_bilinear_form_1 n :=
    LinearMap.BilinForm.ext_basis (matrix_parameter_basis n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.eva_110]
      simp [matrix_bilinear_form_1, matrix_parameter_basis, matrix_parameter_pairing]
    · rw [t1, t2, G.unflatten_column]
      simp [matrix_bilinear_form_1, matrix_parameter_basis, matrix_parameter_pairing, Pi.single_apply, eq_comm]
    · rw [t2, t1, matrix_pairing_skew_1, G.unflatten_column]
      simp [matrix_bilinear_form_1, matrix_parameter_basis, matrix_parameter_pairing, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.elliptic_quotient_parameter]
      simp [matrix_bilinear_form_1, matrix_parameter_basis, matrix_parameter_pairing])
  replace k : ∀ a b, matrix_parameter_pairing (T a) (T b) = matrix_parameter_pairing a b :=
    fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => mem_prime_lattice_iff.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [parameter_basis_repr, Sum.elim_inl, ← (pairing_parameter_basis a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (pairing_parameter_basis a i).2] at hz
      exact ⟨-z, by rw [parameter_basis_repr, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (matrix_parameter_basis n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := mem_prime_lattice_iff.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end

section
open ExplicitBounds_1.torsion_conjecture
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev galois_matrix_parameter_space (L : padic_galois_group) (n : Type) :=
  number_field_extension_data_1 L →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)

def theta_galois_compatibility {L : padic_galois_group} (E : ℚ → rational_alg_closure) (θ : matrix_parameter_space n →
    rational_alg_closure) (Φ : galois_matrix_parameter_space L n) : Prop :=
  ∀ τ (a a' : matrix_parameter_space n), Φ τ a = a' → ∃ c : rational_alg_closure, c ≠ 0 ∧
    (fun b => τ.1 (residue_matrix_weight 4 E θ a b)) = c • residue_matrix_weight 4 E θ a'

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

variable {K M L : padic_galois_group} [NumberField K] [NumberField M] [NumberField L] {A : ProperIntegralVariety K}
    {e : rational_alg_closure →+* ℂ}
  {ε : ℚ → rational_alg_closure} {g l : ℕ} {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n ι : Type}
    [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)}

theorem lattice_torsion_card_le {N g : ℕ} (is_compatible_lie_extension : N ≠ 0) :
    {y : matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g) | N • y = 0}.Finite ∧
    {y : matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g) | N • y = 0} ⊆
      Set.range fun b : paired_residue_indices (Fin g) N =>
        (matrix_parameter_of_residues b : matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := exists_residue_pair_mod_lattice is_compatible_lie_extension ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

end

end
