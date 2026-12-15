import P.FiniteRelationWitnesses_M99403

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.PrimeIdealExtensions
open MvPolynomial Set SmoothHypersurfaces_1.EffectiveForm_1
open Filter hiding map

variable {α K Ω : Type} [Field K] [Field Ω] {l : Filter α} {ψ : α → K → Ω}

variable (l ψ) in
structure EventuallyRingHom : Prop where
  int : ∀ n : ℤ, ∀ᶠ a in l, ψ a n = n
  add : ∀ x y, ∀ᶠ a in l, ψ a (x + y) = ψ a x + ψ a y
  mul : ∀ x y, ∀ᶠ a in l, ψ a (x * y) = ψ a x * ψ a y

theorem exists_eventually_ring_hom [CharZero K] [CharZero Ω] (h : ∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) :
    ∃ ψ : Finset K → K → Ω, EventuallyRingHom atTop ψ := by
  classical
  have m (x : K) : ∀ᶠ S : Finset K in atTop, x ∈ Algebra.adjoin ℚ (S : Set K) :=
    (eventually_ge_atTop {x}).mono fun _ p => Algebra.subset_adjoin (p (Finset.mem_singleton_self x))
  refine ⟨fun S x => if p : x ∈ Algebra.adjoin ℚ (S : Set K) then (h S).some ⟨x, p⟩ else 0, fun n => .of_forall fun S => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [dif_pos (intCast_mem _ n)]
    exact map_intCast (h S).some n
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (add_mem p q), ← map_add]
    rfl
  · filter_upwards [m x, m y] with S p q
    rw [dif_pos p, dif_pos q, dif_pos (mul_mem p q), ← map_mul]
    rfl

theorem aeval_generic_det {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (M : Matrix n n A) :
    aeval (fun p : n × n => M p.1 p.2) (Matrix.mvPolynomialX n n ℤ).det = M.det := by
  rw [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]

theorem finite_bounded_integer_polynomials (ι : Type) [Fintype ι] (b : ℕ) : {P : MvPolynomial ι ℤ | BoundedLatticePairs b P}.Finite :=
  ((Finite.pi' fun _ : Fin b → Option ι => finite_Icc (-b : ℤ) b).image residue_factors_through_zmod).subset fun _ ⟨a, p, e⟩ =>
    ⟨a, fun w => by have := p w; constructor <;> omega, e.symm⟩

namespace EventuallyRingHom
variable (h : EventuallyRingHom l ψ) {ι κ : Type}
include h

theorem exists_bounded_local_ideal_expansion : ∀ᶠ a in l, ψ a 0 = 0 := by simpa using h.int 0
theorem tendsto_of_flat_valuation_transfer : ∀ᶠ a in l, ψ a 1 = 1 := by simpa using h.int 1

theorem cont_diff_and_polynomial_of_linear_generators (y : ι → K) (P : MvPolynomial ι ℤ) : ∀ᶠ a in l, ψ a (aeval y P) = aeval (fun i => ψ a (y i)) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simpa using h.int n
  | add p q hp hq => filter_upwards [hp, hq, h.add (aeval y p) (aeval y q)] with a s t u using by rw [map_add, map_add, u, s, t]
  | mul_X p i hp => filter_upwards [hp, h.mul (aeval y p) (y i)] with a s u using by rw [map_mul, map_mul, aeval_X, aeval_X, u, s]

theorem eval_ne_zero_iff_eventually {x : K} (n : x ≠ 0) : ∀ᶠ a in l, ψ a x ≠ 0 := by
  filter_upwards [h.tendsto_of_flat_valuation_transfer, h.mul x x⁻¹] with a s t using left_ne_zero_of_mul_eq_one (by rw [← t, mul_inv_cancel₀ n, s])

theorem exi_104 (x : K) : ∀ᶠ a in l, ψ a x⁻¹ = (ψ a x)⁻¹ := by
  by_cases n : x = 0
  · exact h.exists_bounded_local_ideal_expansion.mono fun a s => by rw [n, inv_zero, s, inv_zero]
  · filter_upwards [h.tendsto_of_flat_valuation_transfer, h.mul x x⁻¹] with a s t using eq_inv_of_mul_eq_one_right (by rw [← t, mul_inv_cancel₀ n, s])

theorem hol_100 (x y : K) : ∀ᶠ a in l, ψ a (x / y) = ψ a x / ψ a y := by
  filter_upwards [h.exi_104 y, h.mul x y⁻¹] with a s t using by rw [div_eq_mul_inv, div_eq_mul_inv, t, s]

theorem pow (x : K) (n : ℕ) : ∀ᶠ a in l, ψ a (x ^ n) = ψ a x ^ n := by simpa using h.cont_diff_and_polynomial_of_linear_generators (fun _ : Unit => x) (X () ^ n)

theorem exists_section_derivative_matrix {p : ℕ} (u : Fin p → K) (v : Fin p → Fin p → K) :
    ∀ᶠ a in l, ψ a (exists_section_derivative_matrix u v) = exists_section_derivative_matrix (fun i => ψ a (u i)) fun i j => ψ a (v i j) := by
  filter_upwards [h.cont_diff_and_polynomial_of_linear_generators (fun s : Fin p × Fin p => v s.1 s.2 / u s.2) (Matrix.mvPolynomialX _ _ ℤ).det,
    eventually_all.2 fun s : Fin p × Fin p => h.hol_100 (v s.1 s.2) (u s.2)] with a s t
  rw [funext t] at s
  exact (congrArg _ (aeval_generic_det _).symm).trans (s.trans (aeval_generic_det (Matrix.of fun i j => ψ a (v i j) / ψ a (u j))))

theorem exi_138 {p : ℕ} (s : K) (τ u : Fin p → K) (ξ : K) (k) :
    ∀ᶠ a in l, ψ a (exi_138 s τ u ξ k) = exi_138 (ψ a s) (fun i => ψ a (τ i)) (fun i => ψ a (u i)) (ψ a ξ) k := by
  rcases k with (_ | i) | _ | i | i
  · exact .of_forall fun a => (congrArg _ (div_one s)).trans (div_one _).symm
  exacts [h.hol_100 _ _, h.exi_104 _, .of_forall fun _ => rfl, h.exi_104 _]

variable [Fintype ι] {b : ℕ} {y : ι → K}

theorem exists_embedding_transcendental_image (f : IndependentTriple b y) : ∀ᶠ a in l, IndependentTriple b fun i => ψ a (y i) := by
  refine (eventually_all_finite (finite_bounded_integer_polynomials ι b)).2 fun P w => ?_
  by_cases z : P = 0
  · exact .of_forall fun _ _ => z
  · filter_upwards [h.eval_ne_zero_iff_eventually (mt (f P w) z), h.cont_diff_and_polynomial_of_linear_generators y P] with a s t u using (s (t.trans u)).elim

theorem coordinate_derivative_of_simple_root {u : K} {v : ι → K} (r : LocalPeriodChart b y u v) : ∀ᶠ a in l, LocalPeriodChart b (fun i => ψ a (y i)) (ψ a u) fun i => ψ a (v i) := by
  obtain ⟨R, w, r1, r2, add_le_mul_add_div⟩ := r
  have e (Q : MvPolynomial (Option ι) ℤ) : ∀ᶠ a in l, ψ a (aeval (fun o : Option ι => o.elim u y) Q) =
      aeval (fun o : Option ι => o.elim (ψ a u) fun i => ψ a (y i)) Q :=
    (h.cont_diff_and_polynomial_of_linear_generators _ Q).mono fun a s => s.trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
  filter_upwards [e R, eventually_all.2 fun o => e (pderiv o R), h.exists_bounded_local_ideal_expansion, h.eval_ne_zero_iff_eventually r2,
    eventually_all.2 fun i => (h.add (aeval (fun o : Option ι => o.elim u y) (pderiv (some i) R))
      (v i * aeval (fun o : Option ι => o.elim u y) (pderiv none R))).and (h.mul (v i) (aeval (fun o : Option ι => o.elim u y) (pderiv none R)))]
    with a s t z n q
  exact ⟨R, w, by rw [← s, r1, z], t none ▸ n, fun i => by rw [← t, ← t, ← (q i).2, ← (q i).1, add_le_mul_add_div, z]⟩

theorem local_orbit_comparison [Finite κ] {c : ℕ} {g g' : Fin c → κ → K} (r : AuxiliaryPolynomialBounds b y g g') :
    ∀ᶠ a in l, AuxiliaryPolynomialBounds b (fun i => ψ a (y i)) (fun j k => ψ a (g j k)) fun j k => ψ a (g' j k) := by
  refine eventually_all.2 fun k => ?_
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, Q, q, e⟩ := r k
  choose P w hP using q
  filter_upwards [eventually_all.2 fun j => h.cont_diff_and_polynomial_of_linear_generators (Sum.elim y (Sum.elim (fun j => g j (k j)) fun j => g' j (k j))) (P j), h.int N,
    h.cont_diff_and_polynomial_of_linear_generators (Sum.elim (fun j => g j (k j)) Q) (∑ j, X (.inl j) * X (.inr j))] with a s t u
  refine ⟨N, n1, power_growth_estimate_of_le_pow, fun j => ψ a (Q j), fun j => ⟨P j, w j, ?_⟩, ?_⟩
  · beta_reduce
    rw [← hP, s]
    exact congrArg (aeval · (P j)) (funext fun o => by rcases o with _ | _ | _ <;> rfl)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Int.cast_natCast] at t u
    rw [← t, ← u, e]
end EventuallyRingHom

end UniformPoints_1.PrimeIdealExtensions
