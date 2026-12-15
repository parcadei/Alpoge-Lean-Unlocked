import P.ExistsNsmulMemLatticeSpan_M11612
import P.ExistsRightInverseMinorBound_M98117

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PrimeIdealDerivations
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration IsLocalRing
open Ideal (span mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
variable {p m : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {U V : RingExtensionWithParameters p W m}

section
variable (U) (𝒪 : Set (U.S →+* W))
def padic_matrix_polynomial_condition (f : U.S) : Prop := ∀ z ∈ U.FilteredRationalSection, z ∈ 𝒪 → (p : W) ∣ z f
def SubspaceDivisorData (z : U.S →+* W) : Prop := ∀ f, padic_matrix_polynomial_condition U 𝒪 f → (p : W) ∣ z f
def LocalMatrixAlgebraData (z : U.S →+* W) : Prop := ∃ h, ¬ (p : W) ∣ z h ∧ ∀ f, padic_matrix_polynomial_condition U 𝒪 f → (p : U.S) ∣ h * f
variable {U 𝒪} {𝒪' : Set (U.S →+* W)} {z : U.S →+* W}
theorem thi_100 (q : (differential_lie_comparison_reindex p A).IsPrime) {a b : A} (h : (p : A) ∣ a * b) (k : ¬ (p : A) ∣ a) : (p : A) ∣ b :=
  mem_span_singleton.1 ((q.mem_or_mem (mem_span_singleton.2 h)).resolve_left (mt mem_span_singleton.1 k))
theorem SubspaceDivisorData.ex (c : SubspaceDivisorData U 𝒪 z) {h} (k : ¬ (p : W) ∣ z h) : ∃ y ∈ U.FilteredRationalSection, y ∈ 𝒪 ∧ ¬ (p : W) ∣ y h :=
  by_contra fun n => k (c h fun y s o => by_contra fun u => n ⟨y, s, o, u⟩)
theorem SubspaceDivisorData.bounded_multiplier_of_cell_bounds (c : SubspaceDivisorData U 𝒪 z) : LocalMatrixAlgebraData U 𝒪' z → ∃ y ∈ U.FilteredRationalSection, y ∈ 𝒪 ∧ LocalMatrixAlgebraData U 𝒪' y := fun ⟨h, a, b⟩ =>
  let ⟨y, s, o, u⟩ := c.ex a; ⟨y, s, o, h, u, b⟩
variable (w : FourierJacobiConditions p W)
include w
theorem LocalMatrixAlgebraData.is_algebraic_of_mem_adjoin_1 : LocalMatrixAlgebraData U 𝒪 z → SubspaceDivisorData U 𝒪 z := fun ⟨_, a, b⟩ f v => thi_100 w.2.2.1.isPrime (map_mul z _ f ▸ prime_dvd_map z (b f v)) a
variable (eval_sum_smul_basis : analytic_polynomial_family_condition_2)
include eval_sum_smul_basis
theorem co (z : U.S →+* W) : ∃ ε, ∃ P : Ideal U.S, ¬ (p : W) ∣ z ε ∧ P.IsPrime ∧ ∀ f, f ∈ P ↔ (p : U.S) ∣ ε * f := by
  obtain ⟨-, -, -, -, -, n, ε, o, q⟩ := eval_sum_smul_basis p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ differential_lie_comparison_reindex p W := not_forall.1 fun h => w.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  exact ⟨ε i, _, mt mem_span_singleton.2 hi, q i, fun f => Ideal.mem_span_pair.trans ⟨fun ⟨a, b, e⟩ =>
    ⟨ε i * a, by linear_combination (-ε i) * e - b * (o.idem i).eq⟩, fun ⟨c, e⟩ => ⟨c, f, by linear_combination -e⟩⟩⟩
theorem SubspaceDivisorData.algebraic_dependence_over_tower (c : SubspaceDivisorData U 𝒪' z) (k : ∀ y ∈ U.FilteredRationalSection, y ∈ 𝒪' → LocalMatrixAlgebraData U 𝒪 y) : LocalMatrixAlgebraData U 𝒪 z := by
  obtain ⟨ε, P, a, q, e⟩ := co w eval_sum_smul_basis z
  obtain ⟨y, s, o, u⟩ := c.ex a
  obtain ⟨h, b, d⟩ := k y s o
  exact ⟨ε, a, fun f v => (e f).1 ((q.mem_or_mem ((e _).2 ((d f v).mul_left ε))).resolve_left fun t =>
    b (thi_100 w.2.2.1.isPrime (map_mul y ε h ▸ prime_dvd_map y ((e h).1 t)) u))⟩
theorem fin {ι : Type} [Fintype ι] {𝒪 : ι → Set (U.S →+* W)} (d : U.polynomial_ideal_point_set_condition {y | ∃ i, y ∈ 𝒪 i}) (z : U.S →+* W) : ∃ i, LocalMatrixAlgebraData U (𝒪 i) z := by
  obtain ⟨ε, P, a, q, e⟩ := co w eval_sum_smul_basis z
  by_contra n
  choose f v u using fun i => show ∃ f, padic_matrix_polynomial_condition U (𝒪 i) f ∧ f ∉ P from by_contra fun t =>
    n ⟨i, ε, a, fun f v => (e f).1 (by_contra fun s => t ⟨f, v, s⟩)⟩
  obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 ((e (∏ i, f i)).2 ((d _ fun y s ⟨i, o⟩ =>
    (v i y s o).trans (map_dvd y (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))).mul_left ε))
  exact u i h
variable (sum_range_double_even_odd : translation_integral_polynomial_condition) {π : U.S →+* V.S} (a : SurjectiveParabolicLieEndomorphism U V π) {y : V.S →+* W}
include sum_range_double_even_odd a
theorem pull : LocalMatrixAlgebraData U 𝒪 (y.comp π) → LocalMatrixAlgebraData V {z | z.comp π ∈ 𝒪} y := fun ⟨h, b, c⟩ => ⟨π h, b, fun f v =>
  ((sum_range_double_even_odd p W m U w).2 V π a).1 {z | z ∈ 𝒪 ∨ (p : W) ∣ z h} (fun g k => (eval_sum_smul_basis p W m U w).2.2.2.1 g fun z s _ => by_contra fun n =>
    n (k z s (.inr (thi_100 w.2.2.1.isPrime (by
      rw [← map_mul, mul_comm]; exact prime_dvd_map z (c g fun z s o => k z s (.inl o))) n)))) _ fun z s o => by
    rw [map_mul]
    exact o.elim (fun o => (v z s o).mul_left _) fun o => o.mul_right _⟩
theorem push (d : V.auxiliary_matrix_minor) {𝒬} (k : ∀ z ∈ V.FilteredRationalSection, z ∈ 𝒬 → z.comp π ∈ 𝒪) : LocalMatrixAlgebraData V 𝒬 y → LocalMatrixAlgebraData U 𝒪 (y.comp π) := fun ⟨h, b, c⟩ => by
  obtain ⟨ε, P, u, q, e⟩ := co w eval_sum_smul_basis (y.comp π)
  have i := (e p).2 (dvd_mul_left _ _)
  obtain ⟨Q, -, -, rfl⟩ := ((sum_range_double_even_odd p W m U w).2 V π a).2.2.2 P _ q d i fun f t =>
    mem_span_singleton.2 (thi_100 d (map_mul π ε f ▸ prime_dvd_map π ((e f).1 t)) (mt (prime_dvd_map y) u))
  exact ⟨ε, u, fun f v => (e f).1 (Q.mem_of_dvd (thi_100 d (c (π f) fun z s o => v _ ((a.sec_103 z).trans s) (k z s o)) (mt (prime_dvd_map y) b))
    (map_natCast π p ▸ i))⟩
end

section
variable (el : polynomial_integrality_principle) (eps : mv_polynomial_integrality_condition_1) [IsLocalRing A] (P : comm_ring_condition p A)
include P
theorem pm : differential_lie_comparison_reindex p A ≤ maximalIdeal A := haveI := P.2
  (IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
include el eps
theorem lift_unique_of_jacobian (hp : p.Prime) {η : R →+* S} (c : comm_ring_condition p S) (t : ring_hom_condition_1 p η) {x y : S →+* A} (e : x.comp η = y.comp η)
    (r : (residue A).comp x = (residue A).comp y) : x = y := by
  refine (el p R S A η hp c t _ P.2 (mem_span_singleton_self _) (y.comp η) ((mk _).comp y) rfl).unique ⟨RingHom.ext fun s => ?_, e⟩ ⟨rfl, rfl⟩
  obtain ⟨f, f1, f2⟩ := t
  obtain ⟨n, a, b, norm_bound_operator_action, h⟩ := eps _ _ f f1
  let q := fun x : S →+* A => Ideal.quotientMap (differential_lie_comparison_reindex p A) x (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence x)
  let ρ : A ⧸ differential_lie_comparison_reindex p A →+* ResidueField A := Ideal.Quotient.factor (pm P)
  have r' : ρ.comp (q y) = ρ.comp (q x) := Ideal.Quotient.ringHom_ext r.symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (∑ l, q x (a l) * q y (b l))
  have : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by
    have : ρ (mk _ u) = ρ.comp (q x) (∑ l, a l * b l) := by
      rw [hu, map_sum, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_mul, ← DFunLike.congr_fun r' (b l)]; rfl
    rw [norm_bound_operator_action, map_one] at this
    exact ne_of_eq_of_ne this one_ne_zero)
  exact sub_eq_zero.1 ((hu ▸ this.map (mk _)).mul_right_eq_zero.1 (h _ (q x) (q y) (Ideal.Quotient.ringHom_ext (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, f2]; exact congrArg (mk _).comp e)) (mk _ s)))
theorem exists_section_factorization (w : FourierJacobiConditions p W) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) {ι : W →+* A} (s : ∀ x, ∃ a, x - ι a ∈ maximalIdeal A) {y : U.S →+* A} (j : y.comp U.j = ι)
    {τ : Fin m → W} (t : ∀ i, y (U.t i) = ι (τ i)) : ∃ z ∈ U.FilteredRationalSection, y = ι.comp z := by
  have j' : ∀ a, y (U.j a) = ι a := DFunLike.congr_fun j
  obtain ⟨x, x1, deformed_anticommutator⟩ := (eval_sum_smul_basis p W m U w).2.2.1 _ (RingHom.ker_isMaximal_of_surjective ((residue A).comp y) fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨a, h⟩ := s c
    exact ⟨U.j a, (congrArg (residue A) (j' a)).trans (Ideal.Quotient.eq.2 h).symm⟩)
  have cubic_parameter_bound : ∀ a, x (U.j a) = a := DFunLike.congr_fun x1
  have k : ∀ f a, residue A (y f) = residue A (ι a) ↔ mk (differential_lie_comparison_reindex p W) (x f) = mk _ a := fun f a => by
    rw [Ideal.Quotient.eq, ← sub_eq_zero, ← map_sub, ← j', ← map_sub]
    simpa only [Ideal.mem_comap, map_sub x, cubic_parameter_bound, RingHom.mem_ker, RingHom.comp_apply] using SetLike.ext_iff.1 deformed_anticommutator (f - U.j a)
  obtain ⟨z, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, -⟩ := el p _ _ W _ w.1 U.pad U.exists_unique_adic_variable_lift _ w.2.1.2 (mem_span_singleton_self _) (MvPolynomial.eval τ) ((mk _).comp x)
    (MvPolynomial.ringHom_ext (fun a => by simp [cubic_parameter_bound]) fun i => by simpa using (k _ _).1 (congrArg _ (t i)))
  refine ⟨z, RingHom.ext fun a => by simpa using DFunLike.congr_fun determinant_product_equations_of_fintype (.C a), lift_unique_of_jacobian el eps P w.1 U.pad U.exists_unique_adic_variable_lift ?_
    (RingHom.ext fun f => (k f _).2 (DFunLike.congr_fun map_zeta_ratio_inv_action f).symm)⟩
  rw [RingHom.comp_assoc, determinant_product_equations_of_fintype]
  exact MvPolynomial.ringHom_ext (fun a => by simp [j']) fun i => by simp [t]
end

theorem int (hp : p.Prime) (r : IsRegular (p : A)) (q : (differential_lie_comparison_reindex p A).IsPrime) {φ : A →+* A} (l : Lift p φ) (s k : ℕ) :
    ∀ y, (p : A) ^ k ∣ y - p ^ s * φ y → ∃ a : ℤ, (p : A) ^ k ∣ y - a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro y ⟨c, h⟩
    obtain ⟨a, ⟨x, u⟩, v⟩ : ∃ a : ℤ, (p : A) ∣ y - a ∧ (a : A) = p ^ s * a := by
      rcases s with _ | s
      · have := Fact.mk hp
        have : CharP (differential_lie_comparison_reindex p A).ResidueField p := (CharP.charP_iff_prime_eq_zero hp).2 (by
          rw [← map_natCast (algebraMap A _), Ideal.algebraMap_residueField_eq_zero]; exact mem_span_singleton_self _)
        obtain ⟨a, e⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap A (differential_lie_comparison_reindex p A).ResidueField y)).2 (by
          obtain ⟨d, t⟩ := mem_span_singleton.1 (l y)
          rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
          exact mem_span_singleton.2 ⟨-d - p ^ k * c, by linear_combination -t - h⟩))
        exact ⟨a, mem_span_singleton.1 (Ideal.algebraMap_residueField_eq_zero.1 (by rw [map_sub, map_intCast, e, sub_self])), by simp⟩
      exact ⟨0, ⟨p ^ s * φ y + p ^ k * c, by push_cast; linear_combination h⟩, by simp⟩
    have u' := congrArg φ u
    rw [map_sub, map_intCast, map_mul, map_natCast] at u'
    obtain ⟨b, d, e⟩ := ih x ⟨c, r.1 (show (p : A) * _ = p * _ by linear_combination h - u + p ^ s * u' - v)⟩
    exact ⟨a + p * b, d, by push_cast; linear_combination u + p * e⟩

variable {n l k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {g g' g'' f f' G G' ε : transform_compatible n A} {φ : A →+* A}
theorem aeval_eq_zero_iff_linear_tests : val_166 p k g g' ↔ (mk (span {(p : A) ^ k})).mapMatrix g = (mk (span {(p : A) ^ k})).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j), fun h i j => Ideal.Quotient.eq.1 (congrFun₂ h i j)⟩
theorem valuation_endomorphism_of_eq (h : g = g') : val_166 p k g g' := aeval_eq_zero_iff_linear_tests.2 (congrArg _ h)
theorem valuation_endomorphism_condition_symm (h : val_166 p k g g') : val_166 p k g' g := aeval_eq_zero_iff_linear_tests.2 (aeval_eq_zero_iff_linear_tests.1 h).symm
theorem valuation_endomorphism_trans (h : val_166 p k g g') (h' : val_166 p k g' g'') : val_166 p k g g'' := aeval_eq_zero_iff_linear_tests.2 ((aeval_eq_zero_iff_linear_tests.1 h).trans (aeval_eq_zero_iff_linear_tests.1 h'))
theorem valuation_condition_mul_left (f) (h : val_166 p k g g') : val_166 p k (f * g) (f * g') := aeval_eq_zero_iff_linear_tests.2 (by rw [map_mul, map_mul, aeval_eq_zero_iff_linear_tests.1 h])
theorem valuation_condition_mul_right (f) (h : val_166 p k g g') : val_166 p k (g * f) (g' * f) := aeval_eq_zero_iff_linear_tests.2 (by rw [map_mul, map_mul, aeval_eq_zero_iff_linear_tests.1 h])
theorem map_derivation_matrix_eq_sum_1 (z : A →+* B) (h : val_166 p k g g') : val_166 p k (g.map z) (g'.map z) := fun i j =>
  mem_span_singleton.2 ((pow_dvd_of_integral_evaluations z (mem_span_singleton.1 (h i j))).trans (map_sub z (g i j) (g' i j)).dvd)
theorem mixed_monomial_reconstruction (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) {i j} (z : g i j ≠ 0) : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ :=
  sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (a.2 i j z).2)
theorem bifiltration_of_transform (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) : RingBifiltration H μ g := fun _ _ h => by_contra fun z => h.ne (mixed_monomial_reconstruction a z)
theorem bilinear_relation_commute (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) : bounded_bilinear_relation_complexity p H μ A * g = g * bounded_bilinear_relation_complexity p H μ A := Matrix.ext fun i j => by
  rw [bounded_bilinear_relation_complexity, mul_diagonal, diagonal_mul]
  by_cases z : g i j = 0
  · simp [z]
  rw [mixed_monomial_reconstruction a z, mul_comm]
theorem bifiltration_of_weight_splitting : WeightFiltrationSplitting p H μ k G → RingBifiltration H μ G := fun ⟨_, a, _, e⟩ => e ▸ exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (bifiltration_of_transform a)
theorem weight_matrix_splits_filtration : WeightFiltrationSplitting p H μ k (bounded_bilinear_relation_complexity p H μ A) := ⟨1, one_action_witt_lift, valuation_endomorphism_of_eq rfl, (mul_one _).symm⟩
theorem weight_splitting_map (z : A →+* B) : WeightFiltrationSplitting p H μ k G → WeightFiltrationSplitting p H μ k (G.map z) := fun ⟨_, a, c, e⟩ =>
  ⟨_, map_aeval_matrix a z, valuation_endomorphism_trans (map_derivation_matrix_eq_sum_1 z c) (valuation_endomorphism_of_eq (map_one z.mapMatrix)), by rw [e, Matrix.map_mul, map_canonical_polynomial]⟩
theorem weight_splitting_conjugate (a : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) g) : WeightFiltrationSplitting p H μ k G → WeightFiltrationSplitting p H μ k (g * G * g⁻¹) := fun ⟨_, b, c, e⟩ =>
  ⟨_, siegel_arithmetic_action_mul (siegel_arithmetic_action_mul a b) (eval_fixed_of_mem a), valuation_endomorphism_trans (valuation_condition_mul_right _ (valuation_condition_mul_left _ c)) (valuation_endomorphism_of_eq (by rw [mul_one, mul_nonsing_inv _ (analytic_at_det_of_entries a)])), by
    simp only [e, ← mul_assoc, bilinear_relation_commute a]⟩
theorem directional_difference_product_bound (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : RingBifiltration H μ f) : f * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * valuation_of_directional_difference p H μ f := Matrix.ext fun i j => by
  rw [bounded_bilinear_relation_complexity, mul_diagonal, diagonal_mul, valuation_of_directional_difference, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (w i); have := abs_le.1 (w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
def finite_type_countable_fibre_relations (A : Type) [CommRing A] (x : transform_compatible n (ZMod (p ^ k))) : transform_compatible n A := x.map fun c => ((c.cast : ℤ) : A)
theorem map_integral_matrix (z : A →+* B) (x : transform_compatible n (ZMod (p ^ k))) : (finite_type_countable_fibre_relations A x).map z = finite_type_countable_fibre_relations B x := Matrix.ext fun _ _ => map_intCast z _
variable (hp : p.Prime) (P : comm_ring_condition p A) (affine_lie_morphism_of_torsion_fixed : Lift p φ)
include hp P affine_lie_morphism_of_torsion_fixed
theorem germ_rigidity_of_local_constancy (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (q : (differential_lie_comparison_reindex p A).IsPrime) (s : WeightFiltrationSplitting p H μ k G) (s' : WeightFiltrationSplitting p H μ k G') (a : RingBifiltration H μ f)
    (c : com_120 φ G G' f) : ∃ x : transform_compatible n (ZMod (p ^ k)), val_166 p k f (finite_type_countable_fibre_relations A x) := by
  obtain ⟨u, -, u1, rfl⟩ := s
  obtain ⟨v, -, v1, rfl⟩ := s'
  rw [com_120, ← mul_assoc, directional_difference_product_bound w (induced_homology_map a φ), mul_assoc, mul_assoc] at c
  have := valuation_endomorphism_trans (valuation_endomorphism_trans (valuation_endomorphism_condition_symm (valuation_condition_mul_right f v1)) (valuation_endomorphism_of_eq (bilinear_left_cancel P.1 c))) (valuation_condition_mul_left _ u1)
  rw [one_mul, mul_one] at this
  choose x h using fun i j => int hp P.1 q affine_lie_morphism_of_torsion_fixed _ k _ (mem_span_singleton.1 (this i j))
  refine ⟨of fun i j => x i j, fun i j => mem_span_singleton.2 ?_⟩
  have := map_dvd (Int.castRingHom A) ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i j - ZMod.cast (x i j : ZMod (p ^ k))) (p ^ k)).1 (by simp))
  simp only [Nat.cast_pow, map_pow, map_natCast, map_sub, eq_intCast] at this
  exact (dvd_add (h i j) this).trans (sub_add_sub_cancel _ _ _).dvd
variable (o : p ≠ 2) {a : ScaledLaurentMonomialData n m R} (ok : a.AffineRelationSystem p H μ ⊤) {σ : W →+* W}
include o ok
omit affine_lie_morphism_of_torsion_fixed
theorem controlled_fiber_map_unique {x} : ControlledFiberMap p H a φ x G → ControlledFiberMap p H a φ x G' → G = G' := fun ⟨_, t, e⟩ ⟨_, t', e'⟩ => by
  rw [e, e', ((finite_scale_index.SelfAdjointLieProjection.local_condition_of_mem_1 ok).exists_unique_self_adjoint_projection hp (finite_scale_index.SelfAdjointLieProjection.bounded_matrix_comparison_of_odd_prime hp o P) t.1).unique t t']
theorem is_unit_multiplicity_bound_map {x} (h : ControlledFiberMap p H a φ x G) (u : IsUnit (exists_open_root_multiplicity_bound H μ G)) : IsUnit (exists_open_root_multiplicity_bound H μ (a.G.map x)) := by
  obtain ⟨Y, t, rfl⟩ := h
  have c : val_166 p 1 Y 1 := fun i j => mem_span_singleton.2
    ((pow_one (p : A)).symm ▸ ((finite_scale_index.SelfAdjointLieProjection.local_condition_of_mem_1 ok).projection_congruent_one hp (finite_scale_index.SelfAdjointLieProjection.bounded_matrix_comparison_of_odd_prime hp o P) t.1 t).2 i j)
  refine is_unit_of_congruent P.2 u (pow_one (p : A) ▸ mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← polynomial_expression_map, ← polynomial_expression_map]
  exact congrArg _ (aeval_eq_zero_iff_linear_tests.1 (valuation_endomorphism_trans (valuation_endomorphism_of_eq (one_mul _).symm) (valuation_condition_mul_right _ (valuation_endomorphism_condition_symm c))))
theorem compatible_matrix_locus_map (I : CompatibleRingLift p H μ σ k a U) {z : U.S →+* A} (h : ControlledFiberMap p H a φ (z.comp I.x) G) (e : z.comp I.c.φ = φ.comp z) :
    com_120 φ G (I.c.G.map z) (I.e.map z) :=
  let ⟨_, b, c⟩ := I.fr.2.2.2
  controlled_fiber_map_unique hp P o ok (map_eval_specialization b e) h ▸ compatible_matrix_map c e

end finite_scale_index.period_coordinate_list.PrimeIdealDerivations
