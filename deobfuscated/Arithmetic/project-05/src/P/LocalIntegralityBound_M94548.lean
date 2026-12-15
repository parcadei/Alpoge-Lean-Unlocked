import P.LocalIntegralityBound_M82788
import P.StableOfIntegralPairing_M88298

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {h j m n r t : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν : ℂ} {R : Subring ℂ}
    {z : period_coordinate_space (Fin h)}
  {v w : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin h)} {A : ValuationSubring ℂ}

theorem projective_polynomial_condition.local_integrality_bound {ι : Type} {x : ι → ℂ} {ν' : ℂ} (p : projective_polynomial_condition R x ν) (q : ∀ i,
    x i / ν' ∈ R) :
    ν / ν' ∈ R :=
  have ⟨_, _, i, i₀, k⟩ := p
  div_mul_div_cancel₀ i₀ ▸ R.mul_mem k (q i)

variable (W v w n) in
structure ScaledAdjointPair : Prop where
  left : IntegralPeriodEndomorphism W v
  right : IntegralPeriodEndomorphism W w
  adjoint : ∀ a c, real_pairing (w a) c = real_pairing a (v c)
  square : ∀ a, v (w (v a)) = n • v a

namespace ScaledAdjointPair

theorem symm (p : ScaledAdjointPair n W v w) : ScaledAdjointPair n W w v := by
  have adj (a c) : real_pairing (v a) c = real_pairing a (w c) := by
    rw [real_pairing_skew_2, ← p.adjoint, ← real_pairing_skew_2]
  refine ⟨p.right, p.left, adj, fun a => real_pairing_ext fun c => ?_⟩
  rw [p.adjoint, adj, p.adjoint, p.square, real_pairing_nsmul_left, real_pairing_nsmul_right,
    p.adjoint]

theorem real_pairing_identity (p : ScaledAdjointPair n W v w) (m : ℕ) (a c) :
    real_pairing ((n + m) • a - 2 • w (v a)) ((n + m) • c - 2 • w (v c)) + 4 * m * real_pairing
      (v a) (v c) = (n + m) ^ 2 * real_pairing a c := by
  have sub (a b c : period_coordinate_space (Fin h)) :
    real_pairing (a - b) c = real_pairing a c - real_pairing b c ∧
    real_pairing c (a - b) = real_pairing c a - real_pairing c b := by
    constructor <;> simp [real_pairing] <;> ring
  simp only [sub, real_pairing_nsmul_left, real_pairing_nsmul_right, p.adjoint, p.square,
    ← p.symm.adjoint a]
  push_cast
  ring

theorem local_integrality_bound [IsLocalRing R] (p : ScaledAdjointPair n W v w) (hW : is_period_matrix W)
    (b : period_subring_compatibility r W κ R) (hr : 2 ≤ r) {B G}
    (hG : TwistedHolomorphicRepresentation W R r t B G) {c : ℕ} (ht : Even (r * (n + m) + t + r)) (hc : (n + m) ^ 2 + c =
      (r ^ j) ^ 2)
    (hB : ∀ a a', B a a' = 4 * m * real_pairing (v a) (v a') + c * real_pairing a a')
    (hz : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) z) ν) (l) :
    period_lattice_term W κ (r ^ 2) ((n + m) • z - 2 • w (v z)) l * G z / ν ^ (r ^ j) ^ 2 ∈ R :=
  (((p.right.comp p.left).period_lattice_comparison hW b (by omega) (n + m) l).mul hG).local_integrality_bound hW b hr ht
    (fun a a' => by
    rw [Pi.add_apply, Pi.add_apply, hB, ← add_assoc, ← hc]
    exact (congrArg (· + _) (p.real_pairing_identity m a a')).trans (by push_cast; ring)) hz

end ScaledAdjointPair

theorem even_of_square_relation {c : ℕ} (e : n ^ 2 + c = (r ^ j) ^ 2) : Even (r * n + c * (r * 1) + r) := by
  rw [show r * n + c * (r * 1) + r = r * (n + c + 1) by ring, Nat.even_mul, or_iff_not_imp_left,
    Nat.not_even_iff_odd, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add,
      ← Nat.odd_pow_iff two_ne_zero (n := n),
    ← Nat.odd_add, e]
  exact fun o => o.pow.pow

theorem exists_strictly_differentiable_linearization (A : ValuationSubring ℂ) : ∃ f : ℂ → Additive A.ValueGroupˣ,
    (∀ x ≠ 0, ∀ y ≠ 0, f (x * y) = f x + f y ∧ (f x ≤ f y ↔ x / y ∈ A)) ∧ ∀ x ≠ 0, ∀ k : ℕ,
      f (x ^ k) = k • f x := by
  classical
  refine ⟨fun x =>
    if o : x = 0 then 0 else .ofMul (.mk0 (A.valuation x) (A.valuation.ne_zero_iff.2 o)),
    fun x x₀ y y₀ => ⟨?_, ?_⟩, fun x x₀ k => ?_⟩
  · simp only [x₀, y₀, mul_ne_zero x₀ y₀, dite_false]
    exact Units.ext (map_mul _ _ _)
  · simp only [x₀, y₀, dite_false]
    rw [← A.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (A.valuation.ne_zero_iff.2 y₀))]
    rfl
  · simp only [x₀, pow_ne_zero k x₀, dite_false]
    exact Units.ext (map_pow _ _ _)

variable (b : period_subring_compatibility r W κ A.toSubring) (hW : is_period_matrix W) (hr : 2 ≤ r)
include b hW hr

theorem period_subring_compatibility.exists_field_of_definition (z) :
    ∃ l, projective_polynomial_condition A.toSubring (period_lattice_term W κ (r ^ 2) z) (period_lattice_term W κ
      (r ^ 2) z l) := by
  have r₀ := NeZero.mk (show r ^ 2 ≠ 0 by positivity)
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : paired_residue_indices (Fin h) (r ^ 2) =>
    A.valuation (period_lattice_term W κ (r ^ 2) z (integer_series_to_laurent c))
  choose u hu d hd using b.exists_rational_derivation_eigenvalue hW r₀.out
  have c₀ : period_lattice_term W κ (r ^ 2) z (integer_series_to_laurent c) ≠ 0 :=
    fun o => (b.normalized_gap_basis_bound hW hr z).elim fun l ne =>
    right_ne_zero_of_mul ((hd l z).symm.trans_ne ne) (by simpa [o] using hc (d l))
  refine ⟨integer_series_to_laurent c, c₀, fun l => ?_, integer_series_to_laurent c, c₀, (div_self c₀).symm ▸ one_mem _⟩
  rw [hd, mul_div_assoc]
  refine mul_mem (hu l) ((A.valuation_le_one_iff _).1 ?_)
  rw [map_div₀]
  exact div_le_one_of_le₀ (hc _) zero_le

theorem ScaledAdjointPair.exists_nonzero_period_term (p : ScaledAdjointPair n W v w) (n₀ : n ≠ 0) (m₀ : m ≠ 0)
    (hm : n + m = r ^ j)
    (fix : v z = z) (hz : projective_polynomial_condition A.toSubring (period_lattice_term W κ (r ^ 2) z) ν) :
    ∃ l, period_lattice_term W κ (r ^ 2) ((n + m) • z - 2 • w z) l ≠ 0 ∧
      ν ^ (r ^ j) ^ 2 / (period_lattice_term W κ (r ^ 2) ((n + m) • z - 2 • w z) l * ν ^ (4 * m)) ∈
        A := by
  have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  have r₀ : r ≠ 0 := by omega
  choose l hl using b.exists_field_of_definition hW hr
  obtain ⟨eta_100, two, pow⟩ := exists_strictly_differentiable_linearization A
  obtain ⟨f, hf⟩ :
    ∃ f : period_coordinate_space (Fin h) → _, ∀ {z ν}, projective_polynomial_condition A.toSubring (period_lattice_term W κ (r ^ 2) z) ν →
      eta_100 ν = f z :=
        ⟨_, fun {z ν} k => le_antisymm ((two _ k.1 _ (hl z).1).2.2 (k.local_integrality_bound (hl z).2.1))
        ((two _ (hl z).1 _ k.1).2.2 (k.2.1 _))⟩
  have le {x y z ξ η ν} (a : projective_polynomial_condition A.toSubring (period_lattice_term W κ (r ^ 2) x) ξ)
      (b : projective_polynomial_condition A.toSubring (period_lattice_term W κ (r ^ 2) y) η)
      (c : projective_polynomial_condition A.toSubring (period_lattice_term W κ (r ^ 2) z) ν) (i k : ℕ) :
      (ξ * η ^ i / ν ^ k ∈ A ↔ f x + i • f y ≤ k • f z) ∧ (ν ^ k / (ξ * η ^ i) ∈ A ↔
        k • f z ≤ f x + i • f y) := by
    rw [← hf a, ← hf b, ← hf c, ← pow _ b.1, ← pow _ c.1, ← (two _ a.1 _ (pow_ne_zero i b.1)).1]
    exact ⟨(two _ (mul_ne_zero a.1 (pow_ne_zero i b.1)) _ (pow_ne_zero k c.1)).2.symm,
      (two _ (pow_ne_zero k c.1) _ (mul_ne_zero a.1 (pow_ne_zero i b.1))).2.symm⟩
  have law (x y) : f (x + y) + f (x - y) = 2 • f x + 2 • f y := by
    obtain ⟨ξ, η, p, q, e⟩ := b.period_term_projective_condition hW hr (hl x) (hl y)
    rw [← hf p, ← hf q, ← (two _ p.1 _ q.1).1, e,
      (two _ (pow_ne_zero 2 (hl x).1) _ (pow_ne_zero 2 (hl y).1)).1,
      pow _ (hl x).1, pow _ (hl y).1, hf (hl x), hf (hl y)]
  have key {v w} (p : ScaledAdjointPair n W v w) (x) :
      n • f ((n + m) • x - 2 • w (v x)) + (4 * m) • f (w (v x)) = (n * (n + m) ^ 2) • f x := by
    refine reflection_scaling_inequality law (β := (w ∘ₗ v).toAddMonoidHom) n₀ (fun x =>
      p.symm.square _) (fun x => ?_) rfl x
    obtain ⟨c, hc⟩ :=
      Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (Nat.lt_pow_self hr (n := n)).le 2)
    have := p.local_integrality_bound (m := 0) hW b hr ((integral_period_endomorphism_zero.period_lattice_comparison hW b r₀ 1 (l x)).pow c)
      (even_of_square_relation hc.symm) hc.symm (by simp) (hl x) (l (n • x - 2 • w (v x)))
    simp only [Pi.pow_apply, LinearMap.zero_apply, smul_zero, sub_zero, one_smul] at this
    exact le_of_add_le_add_right (((le (hl _) (hl x) (hl x) _ _).1.1 this).trans_eq (by
      rw [hc, add_nsmul]))
  have sq : (n + m) ^ 2 + 0 = (r ^ j) ^ 2 := by rw [hm, add_zero]
  have low := p.symm.local_integrality_bound hW b hr ((p.right.twisted_holomorphic_of_period_matrix hW b r₀ (l (w z))).pow (2 * m))
    (by simpa using even_of_square_relation sq) sq (fun a a' => by
      simp; ring) hz (l ((n + m) • z - 2 • v (w z)))
  rw [Pi.pow_apply, ← pow_mul, ← mul_assoc, ← hm] at low
  replace low := nsmul_le_nsmul_right ((le (hl _) (hl (w z)) hz _ _).1.1 low) n
  have scale : f (v (w z)) = n • n • f z := by
    have zero : f 0 = 0 := by simpa using quadratic_form_nat_linear_combination law 0 0 z z
    simpa [show v (w z) = n • z by
      simpa only [fix] using p.square z, sq, ← mul_nsmul', ← natCast_zsmul, pow_two,
      mul_zsmul] using quadratic_form_nat_linear_combination law n 0 z z
  rw [← mul_nsmul', ← key p.symm z, nsmul_add, add_le_add_iff_left, scale, smul_comm] at low
  replace low := le_of_nsmul_le_nsmul_right n₀ (le_of_nsmul_le_nsmul_right (n := 4 * m) (by
    omega) low)
  refine ⟨l _, (hl _).1, (le (hl _) hz hz _ _).2.2 (le_of_nsmul_le_nsmul_right n₀ ?_)⟩
  rw [← hm, ← mul_nsmul', ← key p z, fix, nsmul_add, smul_comm n (4 * m)]
  exact add_le_add_right (nsmul_le_nsmul_right low _) _

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h k n q r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν μ : ℂ} {R₀ R : Subring ℂ}
    {Γ : Subgroup (RingAut ℂ)}
  {X : ComplexTorusAction g k Γ} {N Q' : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin h)}
    {Q : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin g)} {a : period_coordinate_space (Fin g)}

theorem projective_polynomial_condition.mono {ι : Type} {x : ι → ℂ} (p : projective_polynomial_condition R₀ x ν) (le : R₀ ≤ R) :
    projective_polynomial_condition R x ν :=
  ⟨p.1, fun i => le (p.2.1 i), p.2.2.imp fun _ k => ⟨k.1, le k.2⟩⟩

theorem ComplexTorusAction.CompatibleTorusMaps.local_integrality_bound [IsLocalRing R] (e : X.CompatibleTorusMaps W N Q' Q q n)
    (b : period_subring_compatibility r W κ R)
    (hr : 2 ≤ r) {d : ℕ} {F : period_coordinate_space (Fin g) →
      ℂ} (hF : period_function_condition_1 X.Ω X.lattice (r ^ 4 * q * (4 * d)) F)
    (int : X.IntegralAt_1 r R F) (ha : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) (N (r ^ 2 • a))) ν) :
    F a / ν ^ (4 * d) ∈ R := by
  have r₀ : r ≠ 0 := by omega
  obtain ⟨A, le, dom⟩ := exists_compatible_valuation R
  obtain ⟨left, w, right, adj, n, n₀, sq⟩ := e.exists_pairing_multiple
  have p : ScaledAdjointPair n W (N ∘ₗ Q) w := ⟨left, right, adj, fun _ => sq _⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hr (n := n + d))
  have hm : n + (d + (c + 1)) = r ^ (n + d) := by omega
  have fix : (N ∘ₗ Q) (N (r ^ 2 • a)) = N (r ^ 2 • a) := congrArg N (e.retract _)
  obtain ⟨l, l₀, inv⟩ := p.exists_nonzero_period_term (b.mono le) e.exi_130 hr n₀ (by omega) hm fix (ha.mono le)
  obtain ⟨finset_spec, -, i, i₀, hi⟩ := id ha
  have sq : (n + (d + (c + 1))) ^ 2 + 0 = (r ^ (n + d)) ^ 2 := by rw [hm, add_zero]
  have form := left.twisted_holomorphic_of_period_matrix e.exi_130 b r₀ i
  have one := p.local_integrality_bound e.exi_130 b hr (form.pow (2 * (d + (c + 1)))) (by
    simpa using even_of_square_relation sq) sq
    (fun _ _ => by simp; ring) ha l
  have two := p.local_integrality_bound e.exi_130 b hr ((form.pow (2 * (c + 1))).mul (e.symmetric_form_representation r₀ hF int))
    (by simpa using even_of_square_relation sq) sq (fun _ _ => by simp; ring) ha l
  simp only [Pi.mul_apply, Pi.pow_apply, fix, e.retract] at one two
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ 2) a, inv_smul_smul₀ (by
    positivity), Nat.cast_smul_eq_nsmul] at two
  generalize period_lattice_term W κ (r ^ 2) (_ - _) l = y at l₀ inv one two
  generalize period_lattice_term W κ (r ^ 2) _ i = x at i₀ hi one two
  have s₀ := pow_ne_zero ((r ^ (n + d)) ^ 2) finset_spec
  generalize ν ^ (r ^ (n + d)) ^ 2 = s at s₀ inv one two
  have unit := dom (y * ν ^ (4 * (d + (c + 1))) / s) (by
    convert R.mul_mem one (R.pow_mem hi (4 * (d + (c + 1)))) using 1
    rw [div_pow]
    field_simp
    ring) (inv_div _ s ▸ inv)
  convert R.mul_mem (R.mul_mem two (R.pow_mem hi (4 * (c + 1)))) unit using 1
  rw [div_pow]
  field_simp
  ring

theorem matrix_ring_condition_of_two_le (hr : 2 ≤ r) : geometric_rank_condition r := by
  intro g h k Γ X W N Q' Q q n κ R₀ R _ m ψ e b le basis
  obtain ⟨d, hd⟩ : ∃ d, 4 * (64 * q) = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by have := e.ne_zero; omega)).symm⟩
  have deg : (16 * r ^ 2 * q) ^ 2 = r ^ 4 * q * (4 * (64 * q)) := by ring
  rw [deg] at basis ⊢
  let y (a) := period_lattice_term W κ (r ^ 2) (N (r ^ 2 • a))
  have span (l l') : ∃ c : Fin m → ℂ, (∀ i, c i ∈ R) ∧ ∀ a ν, y a l * y a l' ^ d / ν = ∑ i,
    c i * (ψ i a / ν) := by
    obtain ⟨form, int⟩ := e.odd_power_product_relation b (by omega) l l' (d := d) ⟨128 * q - 1, by omega⟩ rfl
    obtain ⟨c, hc, mem⟩ := basis.integral_solution_of_inverse_matrices _ (hd ▸ form)
    refine ⟨c, fun i => le (mem int i), fun a ν => (congrArg (· / ν) (congrFun hc a)).trans ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have bound {S : Subring ℂ} [IsLocalRing S] (le : R₀ ≤ S) {a ν} (p : projective_polynomial_condition S (y a) ν) (i) :
      ψ i a / ν ^ (d + 1) ∈ S :=
        hd ▸ e.local_integrality_bound (b.mono le) hr (basis.form i) (fun j x o => le (basis.integral i j x o)) p
  have down {a μ} (p : projective_polynomial_condition R (ψ · a) μ) : ∃ ν, projective_polynomial_condition R (y a) ν ∧ ν ^ (d + 1) / μ ∈ R := by
    obtain ⟨A, le', dom⟩ := exists_compatible_valuation R
    have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
    obtain ⟨l, hl⟩ := (b.mono (le.trans le')).exists_field_of_definition e.exi_130 hr (N (r ^ 2 • a))
    have mem (l') : y a l' * y a l ^ d / μ ∈ R := (span l' l).elim fun c k =>
      k.2 a μ ▸ sum_mem fun i _ => mul_mem (k.1 i) (p.2.1 i)
    have top : y a l ^ (d + 1) / μ ∈ R := pow_succ' (y a l) d ▸ mem l
    have l₀ : y a l ≠ 0 := hl.1
    refine ⟨_, ⟨l₀, fun l' => ?_, l, l₀, (div_self l₀).symm ▸ one_mem _⟩, top⟩
    convert R.mul_mem (mem l') (dom _ top (inv_div _ μ ▸ (p.mono le').local_integrality_bound
      (bound (le.trans le') hl))) using 1
    have := p.1
    field_simp
    ring
  intro a μ p
  obtain ⟨ν, hν, top⟩ := down p
  refine ⟨fun a' μ' p' => ?_, fun s F hF int => ?_⟩
  · obtain ⟨ν', hν', -⟩ := down p'
    obtain ⟨-, ξ, -, k, -⟩ := (b.mono le).period_term_projective_condition e.exi_130 hr hν hν'
    rw [← map_sub, ← smul_sub] at k
    obtain ⟨h_loc_13854, -, l, l₀, hl⟩ := id k
    obtain ⟨c, hc, sum⟩ := span l l
    obtain ⟨i, i₀, hi⟩ := exists_nonzero_period_term hc (bound le k)
      (sum _ _ ▸ div_ne_zero (mul_ne_zero l₀ (pow_ne_zero _ l₀)) (pow_ne_zero _ h_loc_13854))
      (by rw [← sum, ← pow_succ', inv_div, ← div_pow]; exact pow_mem hl _)
    exact ⟨_, pow_ne_zero _ h_loc_13854, bound le k, i, (div_ne_zero_iff.1 i₀).1,
      inv_div _ (ξ ^ (d + 1)) ▸ hi⟩
  · convert R.mul_mem (e.local_integrality_bound (b.mono le) hr (d := 64 * q * s) (by convert hF using 1; ring)
      (fun j x o => le (int j x o)) hν) (R.pow_mem top s) using 1
    rw [div_pow, ← pow_mul, ← hd, mul_assoc 4, div_mul_div_cancel₀ (pow_ne_zero _ hν.1)]

end NumberFieldEmbeddings_1

end
