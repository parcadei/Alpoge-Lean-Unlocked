module
public import P.SeparatingIntegralElement_M44104
public import P.UniformWeightedNonvanishing_M24331

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

abbrev polynomial_part := List (List ℕ × ℤ)

namespace polynomial_part

def exists_homogeneous_dot_product (n : ℕ) (c : polynomial_part) : MvPolynomial (Fin n) ℤ :=
  (c.map fun t => C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

def add (p q : polynomial_part) : polynomial_part := p ++ q

def exi_106 (p : polynomial_part) : polynomial_part := p.map fun t => (t.1, -t.2)

def fg_adjoin_and_is_transcendence_basis (p q : polynomial_part) : polynomial_part := add p (exi_106 q)

def combine_exponent_lists (e f : List ℕ) : List ℕ :=
  (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0

def mul (p q : polynomial_part) : polynomial_part :=
  p.flatMap fun s => q.map fun t => (combine_exponent_lists s.1 t.1, s.2 * t.2)

def const (a : ℤ) : polynomial_part := [([], a)]

def pow (p : polynomial_part) : ℕ → polynomial_part
  | 0 => const 1
  | k + 1 => mul p (pow p k)

def exists_complex_lattice_realization (i : ℕ) : polynomial_part := [(List.replicate i 0 ++ [1], 1)]

def bounded_of_pderiv_relations (i : ℕ) (p : polynomial_part) : polynomial_part :=
  p.map fun t => ((List.range (max t.1.length (i + 1))).map
    (fun j => if j = i then t.1.getD j 0 - 1 else t.1.getD j 0), t.2 * (t.1.getD i 0 : ℤ))

def trunc (n : ℕ) (p : polynomial_part) : polynomial_part := p.map fun t => (t.1.take n, t.2)

def weierstrass_sum_sub_coordinates (l : List (polynomial_part × polynomial_part)) : polynomial_part :=
  (l.map fun x => mul x.1 x.2).foldr add []

def exists_taylor_dominance (lam : List ℤ) : polynomial_part :=
  (List.range lam.length).map fun i => (List.replicate i 0 ++ [1], lam.getD i 0)

def shift_polynomial_part (n : ℕ) (lam : List ℤ) (p : polynomial_part) : polynomial_part :=
  p.flatMap fun t => mul [(t.1.take n, t.2)] (pow (exists_taylor_dominance lam) (t.1.getD n 0))

def projective_coefficient (n : ℕ) (p : polynomial_part) (e : List ℕ) : ℤ :=
  ((p.filter fun t => (List.range n).all fun i => t.1.getD i 0 == e.getD i 0).map
    Prod.snd).sum

def compare_polynomial_parts (n : ℕ) (p q : polynomial_part) : Bool :=
  (p ++ q).all fun t => projective_coefficient n p t.1 == projective_coefficient n q t.1

def check_polynomial_part (n : ℕ) (ok : ℕ → Bool) (p : polynomial_part) : Bool :=
  p.all fun t => (List.range n).all fun i => ok i || t.1.getD i 0 == 0

def size (n : ℕ) (p : polynomial_part) : ℕ :=
  (p.map fun t => ((t.1.take n).sum + t.2.natAbs)).sum

end polynomial_part

structure PolynomialLeadingData where
  auxiliary_graph_polynomial : List ℤ
  others : List ℕ
  degree : ℕ
  leading : polynomial_part
  remainder : polynomial_part
  denominator : polynomial_part
  polynomial_parts : List polynomial_part
  delta : polynomial_part
  discriminant : polynomial_part
  exists_integer_of_power_basis_exists_root : polynomial_part × polynomial_part
  intermediate_field_of_pair : polynomial_part × polynomial_part × polynomial_part × polynomial_part
  membership : List (List polynomial_part)
  degree_bound_6 : ℕ
  cover : List (List polynomial_part × List polynomial_part)

abbrev polynomial_index_1 :=
  List ℤ × List ℕ × ℕ × polynomial_part × polynomial_part × polynomial_part × List polynomial_part × polynomial_part × polynomial_part ×
    (polynomial_part × polynomial_part) × (polynomial_part × polynomial_part × polynomial_part × polynomial_part) × List (List polynomial_part) ×
      ℕ × List (List polynomial_part × List polynomial_part)

def PolynomialLeadingData.leading_data_list_equiv : PolynomialLeadingData ≃ polynomial_index_1 where
  toFun s := (s.auxiliary_graph_polynomial, s.others, s.degree, s.leading, s.remainder, s.denominator,
    s.polynomial_parts, s.delta, s.discriminant, s.exists_integer_of_power_basis_exists_root, s.intermediate_field_of_pair, s.membership, s.degree_bound_6,
    s.cover)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable PolynomialLeadingData := Primcodable.ofEquiv _ PolynomialLeadingData.leading_data_list_equiv

instance : Inhabited PolynomialLeadingData :=
  ⟨⟨[], [], 0, [], [], [], [], [], [], ([], []), ([], [], [], []), [], 0, []⟩⟩

namespace PolynomialLeadingData

variable (n : ℕ) (s : PolynomialLeadingData)

open polynomial_part

def augmented_integer_poly : polynomial_part :=
  add (mul s.leading (pow (exists_complex_lattice_realization n) s.degree)) s.remainder

def equations : List polynomial_part :=
  s.augmented_integer_poly n :: (s.others.zip s.polynomial_parts).map fun x => fg_adjoin_and_is_transcendence_basis (mul s.denominator (exists_complex_lattice_realization x.1)) x.2

def boundary_flag_coefficient_bound (i : ℕ) : Bool := i != n && !(s.others.contains i)

def check (ρ : List polynomial_part) (finite_condition_of_radial_contraction : List polynomial_part) : Bool :=
  let m := n + 1
  let G := s.augmented_integer_poly n
  let exists_polynomial_relations_of_integral := s.equations n
  let h_loc_910 := fun i => s.boundary_flag_coefficient_bound n i || i == n
  s.auxiliary_graph_polynomial.length == n && s.others.Nodup && s.others.all (· < n) && 0 < s.degree &&
    s.polynomial_parts.length == s.others.length &&
    check_polynomial_part m (s.boundary_flag_coefficient_bound n) s.leading && check_polynomial_part m h_loc_910 s.remainder &&
    s.remainder.all (fun t => t.1.getD n 0 < s.degree) &&
    check_polynomial_part m (s.boundary_flag_coefficient_bound n) s.denominator && s.polynomial_parts.all (check_polynomial_part m h_loc_910) &&
    check_polynomial_part m (s.boundary_flag_coefficient_bound n) s.discriminant &&
    compare_polynomial_parts m (add (mul s.exists_integer_of_power_basis_exists_root.1 G) (mul s.exists_integer_of_power_basis_exists_root.2 (bounded_of_pderiv_relations n G))) s.discriminant &&
    compare_polynomial_parts m (mul s.leading s.intermediate_field_of_pair.1) s.delta &&
    compare_polynomial_parts m (mul s.denominator s.intermediate_field_of_pair.2.1) s.delta &&
    compare_polynomial_parts m (mul s.discriminant s.intermediate_field_of_pair.2.2.1) s.delta &&
    compare_polynomial_parts m (mul (mul (bounded_of_pderiv_relations n G) (pow s.denominator s.others.length)) s.intermediate_field_of_pair.2.2.2) s.delta &&
    s.membership.length == ρ.length &&
    ((ρ.map (trunc n)).zip s.membership).all (fun x => x.2.length == exists_polynomial_relations_of_integral.length &&
      compare_polynomial_parts m (mul s.delta x.1) (weierstrass_sum_sub_coordinates (x.2.zip exists_polynomial_relations_of_integral))) &&
    s.cover.length == exists_polynomial_relations_of_integral.length &&
    (exists_polynomial_relations_of_integral.zip s.cover).all (fun x => x.2.1.length == ρ.length && x.2.2.length == finite_condition_of_radial_contraction.length &&
      compare_polynomial_parts n (mul (pow (shift_polynomial_part n s.auxiliary_graph_polynomial s.delta) s.degree_bound_6)
              (pow (shift_polynomial_part n s.auxiliary_graph_polynomial x.1) s.degree_bound_6))
        (add (weierstrass_sum_sub_coordinates (x.2.1.zip ρ)) (weierstrass_sum_sub_coordinates (x.2.2.zip finite_condition_of_radial_contraction))))

def distinguished_polynomial_part : polynomial_part := shift_polynomial_part n s.auxiliary_graph_polynomial s.delta

def size : ℕ :=
  n + 1 + (s.auxiliary_graph_polynomial.map Int.natAbs).sum + ((s.delta :: s.equations n).map (polynomial_part.size (n + 1))).sum

end PolynomialLeadingData

abbrev polynomial_parameter_1 := List PolynomialLeadingData × List polynomial_part × List polynomial_part × ℤ

def check_polynomial_parts (n : ℕ) (ρ : List polynomial_part) (c : polynomial_parameter_1) : Bool :=
  let h_loc_18878 := c.1.map (PolynomialLeadingData.distinguished_polynomial_part n)
  c.2.2.2 != 0 && c.2.1.length == ρ.length && c.2.2.1.length == c.1.length &&
    polynomial_part.compare_polynomial_parts n (polynomial_part.add (polynomial_part.weierstrass_sum_sub_coordinates (c.2.1.zip ρ))
      (polynomial_part.weierstrass_sum_sub_coordinates (c.2.2.1.zip h_loc_18878))) (polynomial_part.const c.2.2.2) &&
    (List.range c.1.length).all fun t =>
      ((c.1.getD t default).check n ρ (h_loc_18878.take t))

def list_degree_bound (n : ℕ) (c : polynomial_parameter_1) : ℕ := (c.1.map (PolynomialLeadingData.size n)).sum + n + 1

def checked_polynomial_parts_cover : Prop :=
  ∀ (n : ℕ) (ρ : List polynomial_part) (c : polynomial_parameter_1), check_polynomial_parts n ρ c = true →
    ∃ (V : Fin c.1.length → JacobianSystem (Fin (n + 1))) (lam : Fin c.1.length → Fin n → ℤ),
      (∀ t, (V t).SeparatingIntegralElement ∧ (V t).jacobian_level_condition (list_degree_bound n c) ∧ ∀ l, |lam t l| ≤ list_degree_bound n c) ∧
      (∀ t (j : Fin ρ.length), (V t).Δ * rename Fin.castSucc ((ρ.get j).exists_homogeneous_dot_product n) ∈
        Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin n → K),
        (∀ j : Fin ρ.length, aeval x ((ρ.get j).exists_homogeneous_dot_product n) = 0) →
        ∃ t, (∀ i, aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) ((V t).eqn i) = 0) ∧
          aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) (V t).Δ ≠ 0

def polynomial_specialization_condition_44 : Prop :=
  ∀ (n : ℕ) (ρ : List polynomial_part), ∃ c : polynomial_parameter_1, check_polynomial_parts n ρ c = true

def polynomial_domain_condition_1 : Prop :=
  Computable (fun x : ℕ × List polynomial_part × polynomial_parameter_1 => check_polynomial_parts x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × polynomial_parameter_1 => list_degree_bound x.1 x.2)


def sparse_polynomial_rules : Prop :=
  (∀ (n : ℕ) (p q : polynomial_part), (polynomial_part.add p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n + q.exists_homogeneous_dot_product n) ∧
  (∀ (n : ℕ) (p q : polynomial_part), (polynomial_part.fg_adjoin_and_is_transcendence_basis p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n - q.exists_homogeneous_dot_product n) ∧
  (∀ (n : ℕ) (p q : polynomial_part), (polynomial_part.mul p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n * q.exists_homogeneous_dot_product n) ∧
  (∀ (n : ℕ) (p : polynomial_part) (k : ℕ), (polynomial_part.pow p k).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n ^ k) ∧
  (∀ (n : ℕ) (a : ℤ), (polynomial_part.const a).exists_homogeneous_dot_product n = C a) ∧
  (∀ (n i : ℕ) (hi : i < n), (polynomial_part.exists_complex_lattice_realization i).exists_homogeneous_dot_product n = X ⟨i, hi⟩) ∧
  (∀ (n i : ℕ) (hi : i < n) (p : polynomial_part),
    (polynomial_part.bounded_of_pderiv_relations i p).exists_homogeneous_dot_product n = MvPolynomial.pderiv ⟨i, hi⟩ (p.exists_homogeneous_dot_product n)) ∧
  (∀ (n : ℕ) (lam : List ℤ) (p : polynomial_part), lam.length = n →
    (polynomial_part.shift_polynomial_part n lam p).exists_homogeneous_dot_product n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.exists_homogeneous_dot_product (n + 1))) ∧
  (∀ (n : ℕ) (p : polynomial_part), (polynomial_part.trunc n p).exists_homogeneous_dot_product (n + 1) = rename Fin.castSucc (p.exists_homogeneous_dot_product n)) ∧
  (∀ (n : ℕ) (l : List (polynomial_part × polynomial_part)),
    (polynomial_part.weierstrass_sum_sub_coordinates l).exists_homogeneous_dot_product n = (l.map fun x => x.1.exists_homogeneous_dot_product n * x.2.exists_homogeneous_dot_product n).sum) ∧
  (∀ (n : ℕ) (p q : polynomial_part), polynomial_part.compare_polynomial_parts n p q = true ↔ p.exists_homogeneous_dot_product n = q.exists_homogeneous_dot_product n) ∧
  (∀ (n : ℕ) (ok : ℕ → Bool) (p : polynomial_part), polynomial_part.check_polynomial_part n ok p = true →
    ∀ v ∈ (p.exists_homogeneous_dot_product n).vars, ok v = true) ∧
  (∀ (n : ℕ) (p : polynomial_part), (p.exists_homogeneous_dot_product n).totalDegree ≤ polynomial_part.size n p ∧
    ∀ a, |(p.exists_homogeneous_dot_product n).coeff a| ≤ polynomial_part.size n p) ∧
  (∀ (n : ℕ) (i : Fin n) (d : ℕ) (p : polynomial_part), 0 < d → (∀ t ∈ p, t.1.getD i 0 < d) →
    (p.exists_homogeneous_dot_product n).degreeOf i < d)

def polynomial_family_condition_29 : Prop := sparse_polynomial_rules → checked_polynomial_parts_cover

def polynomial_lifting_condition_16 : Prop :=
  Computable₂ polynomial_part.add ∧ Computable polynomial_part.exi_106 ∧ Computable₂ polynomial_part.mul ∧
  Computable₂ polynomial_part.pow ∧ Computable polynomial_part.const ∧ Computable polynomial_part.exists_complex_lattice_realization ∧
  Computable₂ polynomial_part.bounded_of_pderiv_relations ∧ Computable₂ polynomial_part.trunc ∧ Computable polynomial_part.weierstrass_sum_sub_coordinates ∧
  Computable (fun x : ℕ × List ℤ × polynomial_part => polynomial_part.shift_polynomial_part x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × polynomial_part × polynomial_part => polynomial_part.compare_polynomial_parts x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × List ℕ × polynomial_part =>
    polynomial_part.check_polynomial_part x.1 (fun i => !(x.2.1.contains i)) x.2.2) ∧
  Computable₂ polynomial_part.size

def polynomial_coefficient_condition_18 : Prop := polynomial_lifting_condition_16 → polynomial_domain_condition_1

def polynomial_sequence_bound (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    polynomial_system_size_condition ρ s →
    ∃ (V : Fin (m s) → JacobianSystem (Option ι)) (c : Fin (m s) → ι → ℤ),
      (∀ t, (V t).SeparatingIntegralElement ∧ (V t).jacobian_level_condition (s' s) ∧ ∀ l, |c t l| ≤ s' s) ∧
      (∀ t j, (V t).Δ * rename some (ρ j) ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x)
            ((V t).eqn i) = 0) ∧
          aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x) (V t).Δ ≠ 0

def mv_polynomial_degree_condition_8 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ polynomial_sequence_bound m s'

def polynomial_parametrization_condition : Prop :=
  checked_polynomial_parts_cover → polynomial_specialization_condition_44 → polynomial_domain_condition_1 → mv_polynomial_degree_condition_8

def uniform_polynomial_bound_condition_1 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N k n : ℕ), polynomial_system_size_condition ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, w_arith.derivation_finset_prod (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 8) →
      (∀ j, eval z (ρ j) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z D ∣ M →
      w_arith.derivation_finset_prod M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : Ari_102.Pri_101.PolynomialElimination_2.Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2),
          P ∈ Ari_102.Pri_101.PolynomialElimination_2.weight_filtration_1 p _ _ 1 k ∧
          R ∈ Ari_102.Pri_101.PolynomialElimination_2.weight_filtration_1 p _ _ 1 k ∧
          P ∈ Ari_102.Pri_101.PolynomialElimination_2.weight_filtration_1 p _ _ τ γ ∧
          Ari_102.Pri_101.PolynomialElimination_2.ev (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) _
            (Ari_102.Pri_101.PolynomialElimination_2.integer_witt_lift p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S]
            (x : Ari_102.Pri_101.PolynomialElimination_2.WittCoordinateLift p ι S),
            (∀ j, aeval x (ρ j) = 0) → IsUnit ((aeval x D).coeff 0) →
            Ari_102.Pri_101.PolynomialElimination_2.ev (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) _ x P =
              Ari_102.Pri_101.PolynomialElimination_2.ev (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) _ x
                (Ari_102.Pri_101.PolynomialElimination_2.disjoint_average_norm_dist_bounds p _ _ (X u) * R)) →
      w_arith.derivation_finset_prod (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def multivariate_polynomial_condition_7 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ uniform_polynomial_bound_condition_1 J₀

def polynomial_degree_bound_condition_2 : Prop :=
  computable_polynomial_index_bound_exists → mv_polynomial_degree_condition_8 → multivariate_polynomial_condition_7

end w_arith.AbelianHeights_1
