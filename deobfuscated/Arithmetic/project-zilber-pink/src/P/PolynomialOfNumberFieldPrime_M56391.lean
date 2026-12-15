import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.PrimeMatrixValuationCriterion_M64477
import P.NumberFieldPrime_M86318

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix NumberField Module
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation WeightedIrreducibilityBounds ZeroFreePolydisc EquivariantProjection)

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def extend_matrix (y : Matrix κ κ R) : Matrix (Option κ) (Option κ) R := fun a b =>
  match a, b with
  | some a, some b => y a b
  | none, none => 1
  | _, _ => 0

lemma extend_matrix_mul (y z : Matrix κ κ R) : extend_matrix (y * z) = extend_matrix y * extend_matrix z := by
  ext a b
  cases a <;> cases b <;> simp [extend_matrix, Matrix.mul_apply, Fintype.sum_option]

lemma extend_matrix_one : extend_matrix (1 : Matrix κ κ R) = 1 := by
  ext a b
  cases a <;> cases b <;> simp [extend_matrix, Matrix.one_apply]

lemma extend_matrix_map {S : Type} [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    extend_matrix (y.map f) = (extend_matrix y).map f := by
  ext a b
  cases a <;> cases b <;> simp [extend_matrix]

end

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def tensor_power_matrix (k : ℕ) (Y : Matrix ι ι R) : Matrix (Fin k → ι) (Fin k → ι) R := fun a b => ∏ t, Y (a t) (b t)

lemma tensor_power_matrix_mul (k : ℕ) (Y Z : Matrix ι ι R) : tensor_power_matrix k (Y * Z) = tensor_power_matrix k Y * tensor_power_matrix k Z := by
  ext a b
  simp only [tensor_power_matrix, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma tensor_power_matrix_one (k : ℕ) : tensor_power_matrix k (1 : Matrix ι ι R) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [tensor_power_matrix, Matrix.one_apply]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Matrix.one_apply, ht])

lemma tensor_power_matrix_map {S : Type} [CommRing S] (f : R →+* S) (k : ℕ) (Y : Matrix ι ι R) :
    tensor_power_matrix k (Y.map f) = (tensor_power_matrix k Y).map f := by
  ext a b
  simp [tensor_power_matrix, map_prod]

lemma matrix_entry_product_cons (k : ℕ) (Y : Matrix ι ι R) (x x' : ι) (p q : Fin k → ι) :
    tensor_power_matrix (k + 1) Y (Fin.cons x p) (Fin.cons x' q) = Y x x' * tensor_power_matrix k Y p q := by
  simp [tensor_power_matrix, Fin.prod_univ_succ]

end

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def matrix_degree_condition (k : ℕ) (f : Matrix κ κ R → R) : Prop :=
  ∃ w : (Fin k → Option κ) → (Fin k → Option κ) → R, ∀ y, f y = ∑ p, ∑ q, w p q * tensor_power_matrix k (extend_matrix y) p q

lemma matrix_degree_zero_function (k : ℕ) : matrix_degree_condition k (fun _ : Matrix κ κ R => 0) :=
  ⟨fun _ _ => 0, fun y => by simp⟩

lemma matrix_degree_add {k : ℕ} {f g : Matrix κ κ R → R} (hf : matrix_degree_condition k f) (hg : matrix_degree_condition k g) :
    matrix_degree_condition k (fun y => f y + g y) := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  refine ⟨fun p q => w p q + w' p q, fun y => ?_⟩
  dsimp only
  rw [hw y, hw' y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma matrix_degree_const_mul {k : ℕ} (c : R) {f : Matrix κ κ R → R} (hf : matrix_degree_condition k f) :
    matrix_degree_condition k (fun y => c * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun p q => c * w p q, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma matrix_degree_one_function (k : ℕ) : matrix_degree_condition k (fun _ : Matrix κ κ R => 1) := by
  refine ⟨fun p q => if p = (fun _ => none) ∧ q = (fun _ => none) then 1 else 0, fun y => ?_⟩
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq', tensor_power_matrix, extend_matrix]

omit [Fintype κ] in
lemma sum_functions_successor {M : Type} [AddCommMonoid M] [Fintype κ] {k : ℕ} (F : (Fin (k + 1) → Option κ) → M) :
    ∑ P, F P = ∑ x, ∑ p : Fin k → Option κ, F (Fin.cons x p) := by
  rw [← (Fin.consEquiv fun _ => Option κ).sum_comp, Fintype.sum_prod_type]
  rfl

lemma entry_mul_raises_degree_bound {k : ℕ} (u v : Option κ) {f : Matrix κ κ R → R} (hf : matrix_degree_condition k f) :
    matrix_degree_condition (k + 1) (fun y => extend_matrix y u v * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun P Q => if P 0 = u ∧ Q 0 = v then w (Fin.tail P) (Fin.tail Q) else 0, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  symm
  rw [sum_functions_successor]
  have : ∀ (x : Option κ) (p : Fin k → Option κ), (∑ Q, (if (Fin.cons x p : Fin (k + 1) → Option κ) 0 = u ∧ Q 0 = v
      then w (Fin.tail (Fin.cons x p : Fin (k + 1) → Option κ)) (Fin.tail Q) else 0) *
      tensor_power_matrix (k + 1) (extend_matrix y) (Fin.cons x p) Q) =
      if x = u then ∑ q, w p q * (extend_matrix y u v * tensor_power_matrix k (extend_matrix y) p q) else 0 := by
    intro x p
    rw [sum_functions_successor]
    simp only [Fin.cons_zero, Fin.tail_cons, matrix_entry_product_cons]
    by_cases hx : x = u
    · subst hx
      simp only [true_and, if_true]
      rw [Finset.sum_eq_single v]
      · simp only [if_true]
        try exact Finset.sum_congr rfl fun q _ => by ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ v) h
    · simp [hx]
  simp only [this]
  rw [Finset.sum_eq_single u]
  · simp only [if_true]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma matrix_degree_mono {j k : ℕ} (hjk : j ≤ k) {f : Matrix κ κ R → R} (hf : matrix_degree_condition j f) : matrix_degree_condition k f := by
  induction k, hjk using Nat.le_induction with
  | base => exact hf
  | succ k _ ih =>
    have := entry_mul_raises_degree_bound (none : Option κ) none ih
    simpa [extend_matrix] using this

lemma matrix_degree_entry_pow_mul {j : ℕ} (a : κ × κ) (b : ℕ) {f : Matrix κ κ R → R} (hf : matrix_degree_condition j f) :
    matrix_degree_condition (j + b) (fun y => y a.1 a.2 ^ b * f y) := by
  induction b with
  | zero => simpa using hf
  | succ b ih =>
    have := entry_mul_raises_degree_bound (some a.1) (some a.2) ih
    rw [← add_assoc]
    convert this using 2 with y
    simp [extend_matrix, pow_succ]
    ring

lemma matrix_degree_monomial (α : κ × κ →₀ ℕ) :
    matrix_degree_condition (α.sum fun _ e => e) (fun y : Matrix κ κ R => α.prod fun x e => y x.1 x.2 ^ e) := by
  induction α using Finsupp.induction with
  | zero => simpa using matrix_degree_one_function (R := R) (κ := κ) 0
  | single_add a b f ha hb ih =>
    have h := matrix_degree_entry_pow_mul (R := R) a b ih
    have hs : ((Finsupp.single a b + f).sum fun _ e => e) = (f.sum fun _ e => e) + b := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, add_comm]
    rw [hs]
    convert h using 2 with y
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]

lemma matrix_polynomial_eval_degree_bound (k : ℕ) (P : MvPolynomial (κ × κ) R) (hP : P.totalDegree ≤ k) :
    matrix_degree_condition k (fun y : Matrix κ κ R => MvPolynomial.eval (fun x => y x.1 x.2) P) := by
  have key : ∀ s : Finset (κ × κ →₀ ℕ), s ⊆ P.support →
      matrix_degree_condition k (fun y : Matrix κ κ R => ∑ α ∈ s, P.coeff α * α.prod fun x e => y x.1 x.2 ^ e) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using matrix_degree_zero_function (R := R) (κ := κ) k
    | insert a s ha ih =>
      intro hs
      have h1 := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      have exists_weighted_homogeneous_monic_relation : (a.sum fun _ e => e) ≤ k :=
        (MvPolynomial.le_totalDegree (hs (Finset.mem_insert_self a s))).trans hP
      have h2 := matrix_degree_const_mul (P.coeff a) (matrix_degree_mono exists_weighted_homogeneous_monic_relation (matrix_degree_monomial (R := R) a))
      have := matrix_degree_add h2 h1
      convert this using 2 with y
      rw [Finset.sum_insert ha]
  convert key P.support subset_rfl using 2 with y
  rw [MvPolynomial.eval_eq]
  rfl

end

section
variable {l : ℕ} [Fact l.Prime]

lemma norm_identity_entry_le_one {ι : Type} [DecidableEq ι] (a b : ι) : ‖(1 : Matrix ι ι ℚ_[l]) a b‖ ≤ 1 := by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

lemma norm_tensor_power_sub_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (Y : Matrix ι ι ℚ_[l]) (hY : ∀ p q, ‖Y p q - (1 : Matrix ι ι ℚ_[l]) p q‖ ≤ r) (k : ℕ) :
    ∀ a b, ‖tensor_power_matrix k Y a b - (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) a b‖ ≤ r := by
  induction k with
  | zero =>
    intro a b
    have : a = b := Subsingleton.elim a b
    subst this
    simp [tensor_power_matrix, hr0]
  | succ k ih =>
    intro a b
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, matrix_entry_product_cons]
    have bounded_field_representation_one : (1 : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℚ_[l]) (Fin.cons (a 0) (Fin.tail a))
        (Fin.cons (b 0) (Fin.tail b)) =
        (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0) * (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b) := by
      simp only [Matrix.one_apply, Fin.cons_inj]
      by_cases h1 : a 0 = b 0 <;> by_cases h2 : Fin.tail a = Fin.tail b <;> simp [h1, h2]
    rw [bounded_field_representation_one]
    have hx := hY (a 0) (b 0)
    have hT := ih (Fin.tail a) (Fin.tail b)
    set x := Y (a 0) (b 0)
    set T := tensor_power_matrix k Y (Fin.tail a) (Fin.tail b)
    set u := (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0)
    set v := (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b)
    have hu : ‖u‖ ≤ 1 := norm_identity_entry_le_one _ _
    have wed_100 : ‖v‖ ≤ 1 := norm_identity_entry_le_one _ _
    have pol_110 : ‖T‖ ≤ 1 := by
      have : T = (T - v) + v := by ring
      rw [this]
      exact (Padic.nonarchimedean _ _).trans (max_le (hT.trans hr) wed_100)
    have : x * T - u * v = (x - u) * T + u * (T - v) := by ring
    rw [this]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [norm_nonneg (x - u), norm_nonneg T]
    · rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg (T - v)]

lemma norm_extend_matrix_sub_one_le {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℝ) (hr0 : 0 ≤ r) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖y a b - (1 : Matrix κ κ ℚ_[l]) a b‖ ≤ r) :
    ∀ p q, ‖extend_matrix y p q - (1 : Matrix (Option κ) (Option κ) ℚ_[l]) p q‖ ≤ r := by
  intro p q
  cases p <;> cases q
  · simp [extend_matrix, hr0]
  · simp [extend_matrix, hr0]
  · simp [extend_matrix, hr0]
  · simpa [extend_matrix, Matrix.one_apply] using hy _ _

end

def weighted_matrix_sum_1 {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) (Z : Matrix (Fin n) (Fin n) R) : R :=
  ∑ P, ∑ Q, W P Q * Z P Q

def weighted_matrix_linear_form {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R →ₗ[R] R where
  toFun := weighted_matrix_sum_1 W
  map_add' Z Z' := by simp only [weighted_matrix_sum_1, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r Z := by
    simp only [weighted_matrix_sum_1, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring

section
variable {l : ℕ} [Fact l.Prime]

lemma exists_normal_subgroup_nonvanishing {n c : ℕ}
    (hc : ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
      (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
      ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
        (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0)
    {G : Type} [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l]) (i : ℚ_[l] →+* ℂ) (W : Fin n → Fin n → ℂ)
    (G₂ : Subgroup G) (s : G) (hG₂ : G₂.Normal)
    (hw : ∃ g ∈ G₂, weighted_matrix_sum_1 W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0) :
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
      (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧
      ∀ g ∈ N, weighted_matrix_sum_1 W ((ϱ (s * g₁ * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0 := by
  obtain ⟨g, hg, hz⟩ := hw
  letI : Module ℚ_[l] ℂ := Module.compHom ℂ i
  have eval2_smul_of_is_homogeneous : ∀ (a : ℚ_[l]) (z : ℂ), a • z = i a * z := fun a z => rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ_[l] ℂ,
      φ (weighted_matrix_sum_1 W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz ((Module.forall_dual_apply_eq_zero_iff ℚ_[l] _).1 h)
  set a : Fin n → Fin n → ℚ_[l] := fun P Q => φ (W P Q) with ha
  have h_loc_3621 : ∀ Z : Matrix (Fin n) (Fin n) ℤ_[l],
      φ (weighted_matrix_sum_1 W (Z.map (i.comp PadicInt.Coe.ringHom))) = ∑ P, ∑ Q, (Z P Q : ℚ_[l]) * a P Q := by
    intro Z
    simp only [weighted_matrix_sum_1, map_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.map_apply, mul_comm]
    have : (i.comp PadicInt.Coe.ringHom) (Z P Q) * W P Q = (Z P Q : ℚ_[l]) • W P Q := (eval2_smul_of_is_homogeneous _ _).symm
    rw [this, map_smul, smul_eq_mul]
  have h_loc_14326 : ‖(l : ℚ_[l])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P Q, ‖(l : ℚ_[l]) ^ K * a P Q‖ ≤ 1 := by
    set A : ℝ := ∑ P, ∑ Q, ‖a P Q‖ + 1 with h_arg_14139
    have h_ne_zero_861 : 0 ≤ ∑ P, ∑ Q, ‖a P Q‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hA : 0 < A := by rw [h_arg_14139]; linarith
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hA) h_loc_14326
    refine ⟨K, fun P Q => ?_⟩
    have h_le_6884 : ‖a P Q‖ ≤ A := by
      have h1 : ‖a P Q‖ ≤ ∑ Q', ‖a P Q'‖ :=
        Finset.single_le_sum (f := fun Q' => ‖a P Q'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ Q)
      have h2 : ∑ Q', ‖a P Q'‖ ≤ ∑ P', ∑ Q', ‖a P' Q'‖ :=
        Finset.single_le_sum (f := fun P' => ∑ Q', ‖a P' Q'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ P)
      rw [h_arg_14139]; linarith
    rw [norm_mul, norm_pow]
    calc ‖(l : ℚ_[l])‖ ^ K * ‖a P Q‖ ≤ (1 / A) * A := mul_le_mul hK.le h_le_6884 (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  let cf : Fin n → Fin n → ℤ_[l] := fun P Q => ⟨(l : ℚ_[l]) ^ K * a P Q, hK P Q⟩
  let ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l] :=
    { toFun := fun Z => ∑ P, ∑ Q, Z P Q * cf P Q
      map_add' := fun Z Z' => by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Z => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hξ : ∀ Z, ((ξ Z : ℤ_[l]) : ℚ_[l]) =
      (l : ℚ_[l]) ^ K * φ (weighted_matrix_sum_1 W (Z.map (i.comp PadicInt.Coe.ringHom))) := by
    intro Z
    rw [h_loc_3621, Finset.mul_sum]
    show PadicInt.Coe.ringHom (∑ P, ∑ Q, Z P Q * cf P Q) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [map_mul]
    show (Z P Q : ℚ_[l]) * ((l : ℚ_[l]) ^ K * a P Q) = _
    ring
  have h_loc_4966 : (l : ℚ_[l]) ^ K ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have h_ne_zero_246 : ∀ Z, ξ Z ≠ 0 ↔ φ (weighted_matrix_sum_1 W (Z.map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    intro Z
    constructor
    · intro h h'
      apply h
      have : ((ξ Z : ℤ_[l]) : ℚ_[l]) = 0 := by rw [hξ, h', mul_zero]
      exact Subtype.ext (this.trans PadicInt.coe_zero.symm)
    · intro h h'
      apply h
      have := hξ Z
      rw [h'] at this
      simp only [PadicInt.coe_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left h_loc_4966
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, abv_100⟩ := hc G ϱ ξ G₂ s hG₂ ⟨g, hg, (h_ne_zero_246 _).2 hφ⟩
  refine ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, fun g' hg' hΨ => ?_⟩
  exact (h_ne_zero_246 _).1 (abv_100 g' hg') (by rw [hΨ, map_zero])

end

lemma vanishing_on_finite_index_coset {n : ℕ} {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hadj : ∀ g (m : ℕ), 0 < m → ρ g ∈ Algebra.adjoin ℂ {ρ g ^ m}) (W : Fin n → Fin n → ℂ)
    (H : Subgroup G) [H.Normal] (hH : H.index ≠ 0) (x : G)
    (h0 : ∀ h ∈ H, weighted_matrix_sum_1 W (ρ (x * h)) = 0) : ∀ g, weighted_matrix_sum_1 W (ρ (x * g)) = 0 := by
  intro g
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ := weighted_matrix_linear_form W ∘ₗ LinearMap.mulLeft ℂ (ρ x)
  have hΦ : ∀ Y, Φ Y = weighted_matrix_sum_1 W (ρ x * Y) := fun Y => rfl
  have hm : 0 < H.index := Nat.pos_of_ne_zero hH
  have ten_101 : ∀ t : ℕ, Φ ((ρ g ^ H.index) ^ t) = 0 := by
    intro t
    rw [hΦ, ← map_pow, ← map_pow, ← map_mul]
    exact h0 _ (H.pow_mem (H.pow_index_mem g) t)
  have hmem := hadj g H.index hm
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp0⟩ := hmem
  have hp : Polynomial.aeval (ρ g ^ H.index) p = ρ g := hp0
  have : Φ (ρ g) = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range, map_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [map_smul, ten_101, smul_zero]
  rwa [hΦ, ← map_mul] at this

section
variable (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ)

def indexed_matrix_representation (R : Type) [CommRing R] :
    Matrix κ κ R →* Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) R where
  toFun y := (tensor_power_matrix D (extend_matrix y)).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  map_one' := by
    rw [extend_matrix_one, tensor_power_matrix_one, Matrix.submatrix_one_equiv]
  map_mul' y z := by
    rw [extend_matrix_mul, tensor_power_matrix_mul]
    exact (Matrix.submatrix_mul_equiv (tensor_power_matrix D (extend_matrix y)) (tensor_power_matrix D (extend_matrix z))
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm (Fintype.equivFin _).symm).symm

variable {κ D}

lemma map_induced_matrix {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    (indexed_matrix_representation κ D R y).map f = indexed_matrix_representation κ D S (y.map f) := by
  simp only [indexed_matrix_representation, MonoidHom.coe_mk, OneHom.coe_mk, extend_matrix_map, tensor_power_matrix_map, Matrix.submatrix_map]

lemma induced_matrix_sub_one_bound {l : ℕ} [Fact l.Prime] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖(y - 1) a b‖ ≤ r) : ∀ P Q, ‖(indexed_matrix_representation κ D ℚ_[l] y - 1) P Q‖ ≤ r := by
  intro P Q
  have h1 : (1 : Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) ℚ_[l]) P Q =
      (1 : Matrix (Fin D → Option κ) (Fin D → Option κ) ℚ_[l]) ((Fintype.equivFin _).symm P)
        ((Fintype.equivFin _).symm Q) := by
    rw [← Matrix.submatrix_one_equiv (Fintype.equivFin (Fin D → Option κ)).symm]
    rfl
  rw [Matrix.sub_apply, h1]
  exact norm_tensor_power_sub_one_le r hr0 hr1 _ (norm_extend_matrix_sub_one_le r hr0 y (fun a b => by rw [← Matrix.sub_apply]; exact hy a b)) D _ _

end

theorem mem_adjoin_power_of_unit (hD : E.padic_matrix_nonvanishing_on_coset)
    (h_loc_17465 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m →
        g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m}) :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
    (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
    (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
    (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
      (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧
      ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0 := by
  intro κ _ _ l _ d s
  obtain ⟨c, hc⟩ := hD (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have h_loc_14326 : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have h_loc_5653 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have h_le_6071 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h_loc_14326
  have h_loc_576 : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans h_le_6071) (norm_identity_entry_le_one a b))
  let h_loc_11324 : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, h_loc_576 g a b⟩ : ℤ_[l])
  have h_diff : ∀ g, (h_loc_11324 g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let h_loc_18685 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := h_loc_11324
      map_one' := hinj (by
        show (h_loc_11324 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [h_diff, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (h_loc_11324 (g * h)).map _ = (h_loc_11324 g * h_loc_11324 h).map _
        rw [h_diff, map_mul, Matrix.map_mul, h_diff, h_diff]) }
  have int_109 : ∀ g, (h_loc_18685 g).map PadicInt.Coe.ringHom = ϱ g := h_diff
  let h_loc_11591 : G →* _ := (indexed_matrix_representation κ (s * d) ℤ_[l]).comp h_loc_18685
  let h_cont_107 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp h_loc_11591
  have h_loc_10500 : ∀ g, (h_loc_11591 g).map PadicInt.Coe.ringHom = indexed_matrix_representation κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (indexed_matrix_representation κ (s * d) ℤ_[l] (h_loc_18685 g)).map _ = _
    rw [map_induced_matrix, int_109]
  have h_loc_19504 : ∀ g, h_cont_107 g = (indexed_matrix_representation κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (h_loc_11591 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← h_loc_10500, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → h_cont_107 g ∈ Algebra.adjoin ℂ {h_cont_107 g ^ m} := by
    intro g m hm
    rw [h_loc_19504]
    refine h_loc_17465 _ l i _ (induced_matrix_sub_one_bound _ (by positivity) h_le_6071 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((indexed_matrix_representation κ (s * d) ℚ_[l]).comp ϱ)
  have h_loc_18077 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = weighted_matrix_sum_1 W (h_cont_107 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := matrix_polynomial_eval_degree_bound (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [h_loc_19504, map_induced_matrix]
    refine h1.trans ?_
    simp only [weighted_matrix_sum_1]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [indexed_matrix_representation]
  have exists_weighted_homogeneous_monic_relation : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have exists_residue_derivation_bounds : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, h_le_1248⟩ := h_loc_18077 _ (exists_weighted_homogeneous_monic_relation S)
      have hFg : weighted_matrix_sum_1 WF (h_cont_107 g) ≠ 0 := by
        rw [← h_le_1248, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, size_le_theta_pow, -, -, h_le_5182⟩ := exists_normal_subgroup_nonvanishing hc h_loc_11591 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have h_loc_11437 : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at size_le_theta_pow
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨PolynomialMatrixIntegrals, h_le_3994⟩ := h_loc_18077 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, weighted_matrix_sum_1 PolynomialMatrixIntegrals (h_cont_107 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := vanishing_on_finite_index_coset h_cont_107 hadj PolynomialMatrixIntegrals N h_loc_11437 (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← h_le_3994] at this
        exact hg' this
      obtain ⟨h, hh, eva_108⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | h_mem_889
      · rwa [h_le_3994]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [h_le_1248]
          exact h_le_5182 h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' h_mem_889
  obtain ⟨integral_and_residue_independent, hgs⟩ := exists_residue_derivation_bounds Finset.univ
  obtain ⟨WF, h_le_1248⟩ := h_loc_18077 _ (exists_weighted_homogeneous_monic_relation Finset.univ)
  haveI := hG₂
  have h_le_6615 : ∃ h₀ ∈ G₂, weighted_matrix_sum_1 WF (h_cont_107 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := vanishing_on_finite_index_coset h_cont_107 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * integral_and_residue_independent)
    rw [mul_inv_cancel_left, ← h_le_1248, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, abv_100⟩ := exists_normal_subgroup_nonvanishing hc h_loc_11591 i WF G₂ g₀ hG₂ h_le_6615
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg h_loc_18716
    apply h5 g hg
    intro P Q'
    have h_loc_19040 := induced_matrix_sub_one_bound (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) h_loc_14326)
      (ϱ g) (fun a b => (h_loc_18716 a b).le) P Q'
    have hcoe : (((h_loc_11591 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (indexed_matrix_representation κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← h_loc_10500]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((h_loc_11591 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact h_loc_19040
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [h_le_1248]
      exact abv_100 g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)

theorem polynomial_of_number_field_prime (hN : number_field_prime_condition) : kernel_generator_valuation_condition :=
  mem_adjoin_power_of_unit E.prime_matrix_valuation_criterion (fun n l _ i g hg hu m hm =>
    (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm)

theorem multivariate_polynomial_condition_58 : kernel_generator_valuation_condition := polynomial_of_number_field_prime number_field_prime
