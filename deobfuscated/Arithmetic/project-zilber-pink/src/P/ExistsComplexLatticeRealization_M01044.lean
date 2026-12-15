import P.DerivEvalEqSumLinearCoeffMulDeriv_M04843

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix TrivSqZeroExt
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p m : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A R : Type} [CommRing A] [CommRing R]
  {a : ScaledLaurentMonomialData n m R} {x x' : R →+* A} {G G' : transform_compatible n A} {φ : A →+* A}

variable (m A) in
abbrev IteratedIdealBounds := TrivSqZeroExt A (Fin m → A)
variable (a x) in
def ideal_bounds_hom : R →+* IteratedIdealBounds m A where
  toFun f := (x f, fun j => x (a.d j f))
  map_one' := TrivSqZeroExt.ext (map_one x) (funext fun j => (congrArg x (a.d j).map_one_eq_zero).trans (map_zero x))
  map_zero' := TrivSqZeroExt.ext (map_zero x) (funext fun j => (congrArg x (map_zero (a.d j))).trans (map_zero x))
  map_add' f g := TrivSqZeroExt.ext (map_add x f g) (funext fun j => (congrArg x (map_add (a.d j) f g)).trans (map_add x _ _))
  map_mul' f g := TrivSqZeroExt.ext (map_mul x f g) (funext fun j => show x (a.d j (f * g)) =
    x f * x (a.d j g) + x (a.d j f) * x g by simp [mul_comm])
def square_zero_evaluation (ε : Fin m → A) (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0) : IteratedIdealBounds m A →+* A where
  toFun u := u.fst + ε ⬝ᵥ u.snd
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by simp only [fst_add, snd_add, dotProduct_add]; ring
  map_mul' u v := by
    rw [fst_mul, snd_mul, dotProduct_add, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -s u.snd v.snd
theorem exists_dual_derivation_basis_1 : ∃ d : DualDerivationBasis (IteratedIdealBounds m A), ∀ u, d u = inr u.snd :=
  ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun u : IteratedIdealBounds m A => (inr u.snd : IteratedIdealBounds m A)) fun u v => inr_add _ _ _))
    fun u v => show (inr (u * v).snd : IteratedIdealBounds m A) = u * inr v.snd + v * inr u.snd from
      TrivSqZeroExt.ext (by simp) (by simp [snd_mul]), fun _ => rfl⟩
def ideal_evaluation_hom_1 : IteratedIdealBounds m A →+* A := (fstHom A A (Fin m → A)).toRingHom
theorem prime_ring_iterated_extension (P : comm_ring_condition p A) : comm_ring_condition p (IteratedIdealBounds m A) := prime_ring_of_add_equiv_fun (ι := Option (Fin m))
  { (Equiv.piOptionEquivProd (β := fun _ => A)).symm with map_add' := fun u v => funext fun i => by cases i <;> rfl } P
theorem lift_iterated_extension (L' : Lift p φ) : Lift p ((algebraMap A (IteratedIdealBounds m A)).comp (φ.comp ideal_evaluation_hom_1)) := fun u => by
  obtain ⟨c, h⟩ := Ideal.mem_span_singleton.1 (L' u.fst)
  refine Ideal.mem_span_singleton.2 ⟨inl c - inr (u.fst ^ p.pred • u.snd), TrivSqZeroExt.ext ?_ ?_⟩
  · rw [fst_sub, fst_pow, fst_mul, fst_natCast, fst_sub, fst_inl, fst_inr, sub_zero]; exact h
  · rw [snd_sub, snd_pow, ← nsmul_eq_mul, snd_smul, snd_sub, snd_inl, snd_inr, zero_sub, smul_neg]; exact zero_sub _
theorem lift_coordinate_perturbation (fb : exists_unique_controlled_fiber_map_of_lift p H μ Λ a) (P : comm_ring_condition p A) (L' : Lift p φ) {ε : Fin m → A} (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0)
    (uni_109 : (square_zero_evaluation ε s).comp (ideal_bounds_hom a x) = x') (t : ∀ j, x' (a.t j) - x (a.t j) = ε j) (z : ∀ i, φ (ε i) = 0) (b : ControlledFiberMap p H a φ x G)
    (b' : ControlledFiberMap p H a φ x' G') : G' = G - G * ad H.L A (∑ j, ε j • fun c => x (a.A j c)) := by
  obtain ⟨⟨M, c, -⟩, k⟩ := fb _ _ (ideal_bounds_hom a x) (prime_ring_iterated_extension P) (lift_iterated_extension L')
  obtain ⟨d, hd⟩ := exists_dual_derivation_basis_1 (m := m) (A := A)
  obtain rfl : M.map ideal_evaluation_hom_1 = G := (fb A φ x P L').1.unique (map_eval_specialization c ideal_evaluation_hom_1 rfl) b
  obtain rfl : M.map (square_zero_evaluation ε s) = G' := (fb A φ x' P L').1.unique (uni_109 ▸ map_eval_specialization c (square_zero_evaluation ε s) (RingHom.ext fun u =>
    show φ (u.fst + ε ⬝ᵥ u.snd) = φ u.fst + ε ⬝ᵥ 0 by simp [dotProduct, z])) b'
  have DerivationPlaceConditions : ∀ u, square_zero_evaluation ε s (d u) = square_zero_evaluation ε s u - ideal_evaluation_hom_1 u := fun u => (congrArg _ (hd u)).trans
    (show 0 + ε ⬝ᵥ u.snd = u.fst + ε ⬝ᵥ u.snd - u.fst by ring)
  have w : ∀ (j : Fin m) u, ε j * square_zero_evaluation ε s u = ε j * ideal_evaluation_hom_1 u := fun j u => by
    have := s (Pi.single j 1) u.snd
    rw [dotProduct_single_one] at this
    exact (mul_add _ _ _).trans ((congrArg _ this).trans (add_zero _))
  have fl := ((k M c).2.1 d).trans ((congrArg (ad H.L _ · * M) (Finset.sum_eq_zero fun j _ =>
    (congrArg (· • _) ((hd _).trans (inr_zero _))).trans (zero_smul _ _))).trans (by rw [L.ad_zero_2, zero_mul]))
  replace t : ∀ j, square_zero_evaluation ε s (d (ideal_bounds_hom a x (a.t j))) = ε j := fun j =>
    (DerivationPlaceConditions _).trans ((congrArg (· - _) (DFunLike.congr_fun uni_109 _)).trans (t j))
  have modular_invariant_identity : ∀ f, x f = ideal_evaluation_hom_1 (ideal_bounds_hom a x f) := fun _ => rfl
  clear k c b b' uni_109 hd fb
  ext i j
  have := congrArg (square_zero_evaluation ε s) (congrFun₂ fl i j)
  rw [Matrix.add_apply, map_add, map_apply, DerivationPlaceConditions, L.ad_sum_1, Finset.mul_sum, Matrix.sum_apply, map_sum] at this
  rw [L.ad_sum_1, Finset.mul_sum, Matrix.sub_apply, Matrix.sum_apply, eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm]
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun q _ => ?_)) (this.trans (map_zero _))
  rw [L.ad_smul_of_comm_ring, L.ad_smul_of_comm_ring, mul_smul_comm, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, t, w,
    show (fun c => x (a.A q c)) = ideal_evaluation_hom_1 ∘ fun c => ideal_bounds_hom a x (a.A q c) from rfl, map_matrix_ad, ← Matrix.map_mul, map_apply]
theorem exists_complex_lattice_realization (o : a.AffineRelationSystem p H μ Λ) (fb : exists_unique_controlled_fiber_map_of_lift p H μ Λ a) (P : comm_ring_condition p A) (L' : Lift p φ)
    (sq : ∀ f g, (x' f - x f) * (x' g - x g) = 0) (z : ∀ i, φ (x' (a.t i) - x (a.t i)) = 0) (b : ControlledFiberMap p H a φ x G)
    (b' : ControlledFiberMap p H a φ x' G') : G' = G - G * ad H.L A (∑ j, (x' (a.t j) - x (a.t j)) • fun c => x (a.A j c)) := by
  have := P.2
  have ch := finite_scale_index.SelfAdjointLieProjection.SplitInvariantFrame.value_direct_sum_ge_log_card o.exists_unique_adic_variable_lift (Ideal.mem_span_singleton_self (p : A)) (x := x) (δ := x'.toAddMonoidHom - x.toAddMonoidHom)
    (fun f g => show x' (f * g) - x (f * g) = x f * (x' g - x g) + x g * (x' f - x f) by
      rw [map_mul, map_mul]; linear_combination sq f g) o.dt
  exact lift_coordinate_perturbation fb P L' (fun v w => (Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [mul_mul_mul_comm, sq, zero_mul])) (RingHom.ext fun f => (congrArg (x f + ·) (ch f).symm).trans (add_sub_cancel _ _))
    (fun _ => rfl) z b b'

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
