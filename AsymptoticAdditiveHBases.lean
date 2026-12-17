/-
  AsymptoticAdditiveHBases.lean
  Standalone pure Lean 4 (4.37.0) formalization — zero external dependencies,
  zero `sorry`, zero warnings, zero custom axioms.

  Formally certifies the core theorems of:
    "Asymptotic Optimality for Finite Additive h-Bases, the Postage Stamp Problem,
     and Directed Circulant Graphs"
    by Sergio Madrigal
-/

set_option autoImplicit false

namespace AsymptoticAdditiveHBases

-- ============================================================================
-- General helpers & finite sums over `Fin n` and `Nat`
-- ============================================================================

theorem ite_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) (a b : α) : (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq]
  · have hq : ¬q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

def finSum {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]; omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]; omega

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]; omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih => simp [finSum, ih, Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih => simp [finSum, ih, Int.add_mul]

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, h (Fin.last m), ih (fun i => h i.castSucc)]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have h0 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then v else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
          simp [hne]
      rw [h0]; simp
    · have hlt : k.val < m := by
        have := k.isLt
        have hne : k.val ≠ m := fun he => hk (Fin.ext he)
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have h1 : finSum (fun i : Fin m => if i.castSucc = k then v else 0) = v := by
        rw [finSum_congr (g := fun i : Fin m => if i = k' then v else 0)]
        · exact ih k'
        · intro i
          apply ite_iff
          constructor
          · intro h; exact Fin.ext (by simpa [Fin.castSucc, k'] using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa [Fin.castSucc, k'] using congrArg Fin.val h)
      have hne_last : Fin.last m ≠ k := Ne.symm hk
      rw [h1]; simp [hne_last]

theorem finSum_single_eq_val {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i.val = k.val then v else 0) = v := by
  rw [finSum_congr (g := fun i : Fin n => if i = k then v else 0)]
  · exact finSum_single k v
  · intro i
    exact ite_iff ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩ v 0

theorem finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

def natSum (k : Nat) (f : Nat → Int) : Int :=
  match k with
  | 0 => 0
  | m + 1 => natSum m f + f m

theorem natSum_add (k : Nat) (f g : Nat → Int) :
    natSum k (fun j => f j + g j) = natSum k f + natSum k g := by
  induction k with
  | zero => rfl
  | succ m ih => simp [natSum, ih]; omega

theorem natSum_congr (k : Nat) {f g : Nat → Int} (h : ∀ j < k, f j = g j) :
    natSum k f = natSum k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp [natSum, h m (Nat.lt_succ_self m), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

-- ============================================================================
-- Matrices over Int
-- ============================================================================

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def matZero (n : Nat) : Mat n := fun _ _ => 0
def matOne (n : Nat) : Mat n := fun i j => if i = j then 1 else 0
def matAdd {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def matSub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j
def matScale {n : Nat} (c : Int) (A : Mat n) : Mat n := fun i j => c * A i j

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => finSum (fun k => A i k * B k j)

def matVec {n : Nat} (A : Mat n) (v : Fin n → Int) : Fin n → Int :=
  fun i => finSum (fun j => A i j * v j)

def matPow {n : Nat} (A : Mat n) : Nat → Mat n
  | 0 => matOne n
  | k + 1 => matMul (matPow A k) A

def matSum {n : Nat} (k : Nat) (F : Nat → Mat n) : Mat n :=
  match k with
  | 0 => matZero n
  | m + 1 => matAdd (matSum m F) (F m)

theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc
    finSum (fun k => finSum (fun l => A i l * B l k) * C k j)
      = finSum (fun k => finSum (fun l => (A i l * B l k) * C k j)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => (A i l * B l k) * C k j)) := finSum_comm _
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) := by
          apply finSum_congr; intro l; apply finSum_congr; intro k; exact Int.mul_assoc _ _ _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * C k j)) := by
          apply finSum_congr; intro l; exact finSum_mul_left _ _

theorem matMul_one_left {n : Nat} (A : Mat n) : matMul (matOne n) A = A := by
  funext i j
  simp only [matMul, matOne]
  rw [finSum_congr (g := fun k : Fin n => if k = i then A i j else 0)]
  · exact finSum_single i (A i j)
  · intro k
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := Ne.symm h; simp [h, h']

theorem matMul_one_right {n : Nat} (A : Mat n) : matMul A (matOne n) = A := by
  funext i j
  simp only [matMul, matOne]
  rw [finSum_congr (g := fun k : Fin n => if k = j then A i j else 0)]
  · exact finSum_single j (A i j)
  · intro k
    by_cases h : k = j
    · subst h; simp
    · simp [h]

theorem matMul_zero_left {n : Nat} (A : Mat n) : matMul (matZero n) A = matZero n := by
  funext i j; simp [matMul, matZero, finSum_zero]

theorem matMul_zero_right {n : Nat} (A : Mat n) : matMul A (matZero n) = matZero n := by
  funext i j; simp [matMul, matZero, finSum_zero]

theorem matMul_add_left {n : Nat} (A B C : Mat n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; simp only [matMul, matAdd]; rw [← finSum_add]
  apply finSum_congr; intro k; exact Int.add_mul _ _ _

theorem matMul_add_right {n : Nat} (A B C : Mat n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matAdd]; rw [← finSum_add]
  apply finSum_congr; intro k; exact Int.mul_add _ _ _

theorem matMul_sub_left {n : Nat} (A B C : Mat n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; simp only [matMul, matSub]; rw [← finSum_sub]
  apply finSum_congr; intro k; exact Int.sub_mul _ _ _

theorem matMul_sub_right {n : Nat} (A B C : Mat n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matSub]; rw [← finSum_sub]
  apply finSum_congr; intro k; exact Int.mul_sub _ _ _

theorem matMul_scale_left {n : Nat} (c : Int) (A B : Mat n) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j; simp only [matMul, matScale]; rw [← finSum_mul_left]
  apply finSum_congr; intro k; exact Int.mul_assoc _ _ _

theorem matMul_scale_right {n : Nat} (c : Int) (A B : Mat n) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j; simp only [matMul, matScale]; rw [← finSum_mul_left]
  apply finSum_congr; intro k
  rw [← Int.mul_assoc, Int.mul_comm (A i k) c, Int.mul_assoc]

theorem matVec_mul {n : Nat} (A B : Mat n) (v : Fin n → Int) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  simp only [matVec, matMul]
  calc
    finSum (fun k => finSum (fun l => A i l * B l k) * v k)
      = finSum (fun k => finSum (fun l => (A i l * B l k) * v k)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => (A i l * B l k) * v k)) := finSum_comm _
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * v k))) := by
          apply finSum_congr; intro l; apply finSum_congr; intro k; exact Int.mul_assoc _ _ _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * v k)) := by
          apply finSum_congr; intro l; exact finSum_mul_left _ _

theorem matVec_one {n : Nat} (v : Fin n → Int) : matVec (matOne n) v = v := by
  funext i
  simp only [matVec, matOne]
  rw [finSum_congr (g := fun j : Fin n => if j = i then v i else 0)]
  · exact finSum_single i (v i)
  · intro j
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h; simp [h, h']

theorem matVec_sub {n : Nat} (A : Mat n) (u v : Fin n → Int) :
    matVec A (fun i => u i - v i) = fun i => matVec A u i - matVec A v i := by
  funext i; simp only [matVec]; rw [← finSum_sub]
  apply finSum_congr; intro j; exact Int.mul_sub _ _ _

theorem matVec_scale {n : Nat} (A : Mat n) (c : Int) (v : Fin n → Int) :
    matVec A (fun i => c * v i) = fun i => c * matVec A v i := by
  funext i; simp only [matVec]; rw [← finSum_mul_left]
  apply finSum_congr; intro j
  rw [← Int.mul_assoc, Int.mul_comm (A i j) c, Int.mul_assoc]

theorem matPow_add {n : Nat} (A : Mat n) (a b : Nat) :
    matPow A (a + b) = matMul (matPow A a) (matPow A b) := by
  induction b with
  | zero => simp [matPow, matMul_one_right]
  | succ m ih => rw [Nat.add_succ, matPow, matPow, ih, matMul_assoc]

theorem matPow_comm {n : Nat} (A : Mat n) (a b : Nat) :
    matMul (matPow A a) (matPow A b) = matMul (matPow A b) (matPow A a) := by
  rw [← matPow_add, ← matPow_add, Nat.add_comm]

theorem matSum_mul_left {n : Nat} (A : Mat n) (k : Nat) (F : Nat → Mat n) :
    matMul A (matSum k F) = matSum k (fun j => matMul A (F j)) := by
  induction k with
  | zero => simp [matSum, matMul_zero_right]
  | succ m ih => simp [matSum, matMul_add_right, ih]

theorem matSum_mul_right {n : Nat} (k : Nat) (F : Nat → Mat n) (A : Mat n) :
    matMul (matSum k F) A = matSum k (fun j => matMul (F j) A) := by
  induction k with
  | zero => simp [matSum, matMul_zero_left]
  | succ m ih => simp [matSum, matMul_add_left, ih]

theorem matSum_congr {n : Nat} (k : Nat) {F G : Nat → Mat n} (h : ∀ j < k, F j = G j) :
    matSum k F = matSum k G := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp [matSum, h m (Nat.lt_succ_self m), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem matSum_split {n : Nat} (a b : Nat) (F : Nat → Mat n) :
    matSum (a + b) F = matAdd (matSum a F) (matSum b (fun j => F (a + j))) := by
  induction b with
  | zero => funext i j; simp [matSum, matZero, matAdd]
  | succ m ih =>
    funext i j
    have hij := congrFun (congrFun ih i) j
    rw [Nat.add_succ]; simp only [matSum, matAdd] at hij ⊢; omega

-- ============================================================================
-- PART I: Cyclotomic Companion Matrix & Unit-Difference Theorem
-- ============================================================================

def cycloZ (d : Nat) : Mat d :=
  fun i j =>
    (if i.val = j.val + 1 then (1 : Int) else 0) +
    (if j.val + 1 = d then (-1 : Int) else 0)

def cycloZPowFormula (d k : Nat) : Mat d :=
  fun i j =>
    if j.val + k < d then
      if i.val = j.val + k then 1 else 0
    else if j.val + k = d then
      -1
    else
      if i.val + d + 1 = j.val + k then 1 else 0

theorem cycloZ_pow_eq (d : Nat) (k : Nat) (hk : k ≤ d) :
    matPow (cycloZ d) k = cycloZPowFormula d k := by
  induction k with
  | zero =>
    funext i j
    simp only [matPow, matOne, cycloZPowFormula, Nat.add_zero, j.isLt, ↓reduceIte]
    exact ite_iff ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩ 1 0
  | succ m ih =>
    have hm : m ≤ d := Nat.le_of_succ_le hk
    rw [matPow, ih hm]
    funext i j
    simp only [matMul, cycloZ]
    by_cases hj : j.val + 1 = d
    · have hcol : ∀ l : Fin d,
          (if l.val = j.val + 1 then (1 : Int) else 0) + (if j.val + 1 = d then (-1 : Int) else 0) = -1 := by
        intro l
        have hl : l.val ≠ d := Nat.ne_of_lt l.isLt
        simp [hj, hl]
      have hsum : finSum (fun l : Fin d => cycloZPowFormula d m i l *
          ((if l.val = j.val + 1 then (1 : Int) else 0) + (if j.val + 1 = d then (-1 : Int) else 0))) =
          -finSum (fun l : Fin d => cycloZPowFormula d m i l) := by
        rw [← finSum_neg]
        apply finSum_congr; intro l
        rw [hcol l]; omega
      rw [hsum]
      cases m with
      | zero =>
        have h1 : finSum (fun l : Fin d => cycloZPowFormula d 0 i l) = 1 := by
          rw [finSum_congr (g := fun l : Fin d => if l = i then (1 : Int) else 0)]
          · exact finSum_single i 1
          · intro l
            simp only [cycloZPowFormula, Nat.add_zero, l.isLt, ↓reduceIte]
            exact ite_iff ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩ 1 0
        rw [h1]
        simp only [cycloZPowFormula]
        simp [hj]
      | succ m' =>
        have hm1 : m' + 1 < d := by omega
        have hdecomp : ∀ l : Fin d, cycloZPowFormula d (m' + 1) i l =
            (if l.val + (m' + 1) < d ∧ i.val = l.val + (m' + 1) then (1 : Int) else 0) +
            (if l.val + (m' + 1) = d then (-1 : Int) else 0) +
            (if l.val + (m' + 1) > d ∧ i.val + d + 1 = l.val + (m' + 1) then (1 : Int) else 0) := by
          intro l
          simp only [cycloZPowFormula]
          split
          · rename_i hlt
            have hne : ¬ (l.val + (m' + 1) = d) := by omega
            have hng : ¬ (l.val + (m' + 1) > d) := by omega
            simp [hlt, hne, hng]
          · rename_i hge
            split
            · rename_i heq
              simp [heq]
            · rename_i hne
              have hgt : l.val + (m' + 1) > d := by omega
              simp [hge, hgt]
        rw [finSum_congr hdecomp, finSum_add, finSum_add]
        have hdm_lt : d - (m' + 1) < d := by omega
        have ht2 : finSum (fun l : Fin d => if l.val + (m' + 1) = d then (-1 : Int) else 0) = -1 := by
          rw [finSum_congr (g := fun l : Fin d => if l.val = (⟨d - (m' + 1), hdm_lt⟩ : Fin d).val then (-1 : Int) else 0)]
          · exact finSum_single_eq_val ⟨d - (m' + 1), hdm_lt⟩ (-1)
          · intro l; exact ite_iff (by dsimp; omega) (-1) 0
        rw [ht2]
        have hrhs : cycloZPowFormula d (m' + 1 + 1) i j = if i.val = m' then 1 else 0 := by
          simp only [cycloZPowFormula]
          have hgt1 : ¬ (j.val + (m' + 1 + 1) < d) := by omega
          have hne1 : ¬ (j.val + (m' + 1 + 1) = d) := by omega
          simp only [hgt1, hne1, ↓reduceIte]
          exact ite_iff (by omega) 1 0
        rw [hrhs]
        by_cases him : i.val = m'
        · have ht1 : finSum (fun l : Fin d => if l.val + (m' + 1) < d ∧ i.val = l.val + (m' + 1) then (1 : Int) else 0) = 0 := by
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero
            · intro l; have : ¬ (l.val + (m' + 1) < d ∧ i.val = l.val + (m' + 1)) := by omega
              simp [this]
          have ht3 : finSum (fun l : Fin d => if l.val + (m' + 1) > d ∧ i.val + d + 1 = l.val + (m' + 1) then (1 : Int) else 0) = 0 := by
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero
            · intro l; have hl := l.isLt; have : ¬ (l.val + (m' + 1) > d ∧ i.val + d + 1 = l.val + (m' + 1)) := by omega
              simp [this]
          rw [ht1, ht3]; simp [him]
        · by_cases hlt : i.val < m'
          · have ht1 : finSum (fun l : Fin d => if l.val + (m' + 1) < d ∧ i.val = l.val + (m' + 1) then (1 : Int) else 0) = 0 := by
              rw [finSum_congr (g := fun _ => 0)]
              · exact finSum_zero
              · intro l; have : ¬ (l.val + (m' + 1) < d ∧ i.val = l.val + (m' + 1)) := by omega
                simp [this]
            have hl3_lt : i.val + d - m' < d := by omega
            have ht3 : finSum (fun l : Fin d => if l.val + (m' + 1) > d ∧ i.val + d + 1 = l.val + (m' + 1) then (1 : Int) else 0) = 1 := by
              rw [finSum_congr (g := fun l : Fin d => if l.val = (⟨i.val + d - m', hl3_lt⟩ : Fin d).val then (1 : Int) else 0)]
              · exact finSum_single_eq_val ⟨i.val + d - m', hl3_lt⟩ 1
              · intro l; exact ite_iff (by dsimp; omega) 1 0
            rw [ht1, ht3]; simp [him]
          · have hl1_lt : i.val - (m' + 1) < d := by have := i.isLt; omega
            have ht1 : finSum (fun l : Fin d => if l.val + (m' + 1) < d ∧ i.val = l.val + (m' + 1) then (1 : Int) else 0) = 1 := by
              rw [finSum_congr (g := fun l : Fin d => if l.val = (⟨i.val - (m' + 1), hl1_lt⟩ : Fin d).val then (1 : Int) else 0)]
              · exact finSum_single_eq_val ⟨i.val - (m' + 1), hl1_lt⟩ 1
              · intro l; have := i.isLt; exact ite_iff (by dsimp; omega) 1 0
            have ht3 : finSum (fun l : Fin d => if l.val + (m' + 1) > d ∧ i.val + d + 1 = l.val + (m' + 1) then (1 : Int) else 0) = 0 := by
              rw [finSum_congr (g := fun _ => 0)]
              · exact finSum_zero
              · intro l; have hl := l.isLt; have : ¬ (l.val + (m' + 1) > d ∧ i.val + d + 1 = l.val + (m' + 1)) := by omega
                simp [this]
            rw [ht1, ht3]; simp [him]
    · have hj1 : j.val + 1 < d := by have := j.isLt; omega
      let j1 : Fin d := ⟨j.val + 1, hj1⟩
      have hterm : (fun l : Fin d => cycloZPowFormula d m i l *
          ((if l.val = j.val + 1 then (1 : Int) else 0) + (if j.val + 1 = d then (-1 : Int) else 0))) =
          (fun l : Fin d => if l.val = j1.val then cycloZPowFormula d m i j1 else 0) := by
        funext l
        simp only [hj, ↓reduceIte, Int.add_zero]
        by_cases hl : l.val = j.val + 1
        · have hl_eq : l = j1 := Fin.ext hl
          subst hl_eq; simp [j1]
        · simp [hl, j1]
      rw [hterm, finSum_single_eq_val j1 (cycloZPowFormula d m i j1)]
      simp only [cycloZPowFormula, j1]
      have hadd : j.val + 1 + m = j.val + (m + 1) := by omega
      rw [hadd]

theorem cycloZ_sum_zero (d : Nat) :
    matSum (d + 1) (fun k => matPow (cycloZ d) k) = matZero d := by
  funext i j
  have hmatSum_eval : ∀ (m : Nat) (F : Nat → Mat d),
      matSum m F i j = natSum m (fun k => F k i j) := by
    intro m F
    induction m with
    | zero => rfl
    | succ r ih => simp [matSum, matAdd, natSum, ih]
  rw [hmatSum_eval]
  rw [natSum_congr (d + 1) (g := fun k => cycloZPowFormula d k i j)]
  · have hdecomp : ∀ k < d + 1, cycloZPowFormula d k i j =
        (if j.val + k < d ∧ i.val = j.val + k then (1 : Int) else 0) +
        (if j.val + k = d then (-1 : Int) else 0) +
        (if j.val + k > d ∧ i.val + d + 1 = j.val + k then (1 : Int) else 0) := by
      intro k _
      simp only [cycloZPowFormula]
      split
      · rename_i hlt
        have h1 : ¬ (j.val + k = d) := by omega
        have h2 : ¬ (j.val + k > d) := by omega
        simp [hlt, h1, h2]
      · rename_i hge
        split
        · rename_i heq
          simp [heq]
        · rename_i hne
          have hgt : j.val + k > d := by omega
          simp [hge, hgt]
    rw [natSum_congr (d + 1) hdecomp, natSum_add, natSum_add]
    have hnatSingle : ∀ (N a : Nat) (v : Int), a < N →
        natSum N (fun k => if k = a then v else 0) = v := by
      intro N a v ha
      induction N with
      | zero => omega
      | succ m ih =>
        simp only [natSum]
        by_cases ham : a = m
        · subst ham
          have h0 : natSum a (fun k => if k = a then v else 0) = 0 := by
            rw [natSum_congr a (g := fun _ => 0)]
            · clear ha; induction a with | zero => rfl | succ r ihr => simp [natSum, ihr]
            · intro k hk; simp [Nat.ne_of_lt hk]
          rw [h0]; simp
        · have hlt : a < m := by omega
          rw [ih hlt]
          have : m ≠ a := Ne.symm ham
          simp [this]
    have hnatZero : ∀ (N : Nat), natSum N (fun _ => (0 : Int)) = 0 := by
      intro N; induction N with | zero => rfl | succ m ih => simp [natSum, ih]
    have ht2 : natSum (d + 1) (fun k => if j.val + k = d then (-1 : Int) else 0) = -1 := by
      rw [natSum_congr (d + 1) (g := fun k => if k = d - j.val then (-1 : Int) else 0)]
      · exact hnatSingle (d + 1) (d - j.val) (-1) (by have := j.isLt; omega)
      · intro k _; have := j.isLt; exact ite_iff (by omega) (-1) 0
    rw [ht2]
    simp only [matZero]
    by_cases hij : j.val ≤ i.val
    · have ht1 : natSum (d + 1) (fun k => if j.val + k < d ∧ i.val = j.val + k then (1 : Int) else 0) = 1 := by
        rw [natSum_congr (d + 1) (g := fun k => if k = i.val - j.val then (1 : Int) else 0)]
        · exact hnatSingle (d + 1) (i.val - j.val) 1 (by have := i.isLt; omega)
        · intro k _; have := i.isLt; exact ite_iff (by omega) 1 0
      have ht3 : natSum (d + 1) (fun k => if j.val + k > d ∧ i.val + d + 1 = j.val + k then (1 : Int) else 0) = 0 := by
        rw [natSum_congr (d + 1) (g := fun _ => 0)]
        · exact hnatZero (d + 1)
        · intro k hk; have : ¬ (j.val + k > d ∧ i.val + d + 1 = j.val + k) := by omega
          simp [this]
      rw [ht1, ht3]; omega
    · have ht1 : natSum (d + 1) (fun k => if j.val + k < d ∧ i.val = j.val + k then (1 : Int) else 0) = 0 := by
        rw [natSum_congr (d + 1) (g := fun _ => 0)]
        · exact hnatZero (d + 1)
        · intro k _; have : ¬ (j.val + k < d ∧ i.val = j.val + k) := by omega
          simp [this]
      have ht3 : natSum (d + 1) (fun k => if j.val + k > d ∧ i.val + d + 1 = j.val + k then (1 : Int) else 0) = 1 := by
        rw [natSum_congr (d + 1) (g := fun k => if k = i.val + d + 1 - j.val then (1 : Int) else 0)]
        · exact hnatSingle (d + 1) (i.val + d + 1 - j.val) 1 (by omega)
        · intro k _; have := j.isLt; exact ite_iff (by omega) 1 0
      rw [ht1, ht3]; omega
  · intro k hk
    have := cycloZ_pow_eq d k (Nat.le_of_lt_succ hk)
    exact congrFun (congrFun this i) j

theorem cycloZ_pow_period (d : Nat) :
    matPow (cycloZ d) (d + 1) = matOne d := by
  have h0 : matSum (d + 1) (fun k => matPow (cycloZ d) k) = matZero d := cycloZ_sum_zero d
  have h1 : matMul (matSum (d + 1) (fun k => matPow (cycloZ d) k)) (cycloZ d) = matZero d := by
    rw [h0, matMul_zero_left]
  rw [matSum_mul_right] at h1
  have hshift : ∀ m : Nat,
      matAdd (matOne d) (matSum m (fun k => matPow (cycloZ d) (k + 1))) =
      matSum (m + 1) (fun k => matPow (cycloZ d) k) := by
    intro m
    induction m with
    | zero => funext i j; simp [matSum, matPow, matAdd, matZero]
    | succ r ih =>
      funext i j
      have hij := congrFun (congrFun ih i) j
      simp only [matSum, matAdd] at hij ⊢; omega
  have hstep : matAdd (matOne d) (matSum (d + 1) (fun k => matPow (cycloZ d) (k + 1))) =
      matAdd (matSum (d + 1) (fun k => matPow (cycloZ d) k)) (matPow (cycloZ d) (d + 1)) := by
    rw [hshift (d + 1)]; rfl
  have h1' : matSum (d + 1) (fun k => matPow (cycloZ d) (k + 1)) = matZero d := h1
  rw [h1', h0] at hstep
  funext i j
  have hij := congrFun (congrFun hstep i) j
  simp only [matAdd, matZero] at hij; omega

def cycloAlpha (d r : Nat) : Mat d :=
  matSum r (fun j => matPow (cycloZ d) j)

theorem cycloZ_pow_mul_period (d q : Nat) :
    matPow (cycloZ d) (q * (d + 1)) = matOne d := by
  induction q with
  | zero => simp [matPow]
  | succ q' ih => rw [Nat.succ_mul, matPow_add, ih, cycloZ_pow_period, matMul_one_left]

theorem cycloZ_sum_mul_period (d q : Nat) :
    matSum (q * (d + 1)) (fun j => matPow (cycloZ d) j) = matZero d := by
  induction q with
  | zero => rw [Nat.zero_mul]; rfl
  | succ q' ih =>
    rw [Nat.succ_mul, matSum_split, ih]
    have h2 : matSum (d + 1) (fun j => matPow (cycloZ d) (q' * (d + 1) + j)) = matZero d := by
      rw [matSum_congr (d + 1) (G := fun j => matMul (matPow (cycloZ d) (q' * (d + 1))) (matPow (cycloZ d) j))]
      · rw [← matSum_mul_left, cycloZ_sum_zero, matMul_zero_right]
      · intro j _; exact matPow_add (cycloZ d) (q' * (d + 1)) j
    rw [h2]
    funext i j; simp [matAdd, matZero]

/-- Theorem 1 (Cyclotomic Unit-Difference Theorem in `M_d(Z)`). -/
theorem cyclotomic_unit_diff (d r r' k q : Nat)
    (hrr' : r < r') (hr'p : r' < d + 1) (hmk : (r' - r) * k = 1 + q * (d + 1)) :
    let diff := matSub (cycloAlpha d r') (cycloAlpha d r)
    let beta := matMul (matPow (cycloZ d) (d + 1 - r))
                  (matSum k (fun i => matPow (cycloZ d) (i * (r' - r))))
    matMul diff beta = matOne d ∧ matMul beta diff = matOne d := by
  intro diff beta
  let m := r' - r
  have hr' : r' = r + m := by dsimp only [m]; omega
  have hdiff : diff = matMul (matPow (cycloZ d) r) (matSum m (fun j => matPow (cycloZ d) j)) := by
    dsimp only [diff, cycloAlpha]
    rw [hr', matSum_split]
    have hsub : matSub (matAdd (matSum r (fun j => matPow (cycloZ d) j))
                  (matSum m (fun j => matPow (cycloZ d) (r + j))))
                  (matSum r (fun j => matPow (cycloZ d) j)) =
                matSum m (fun j => matPow (cycloZ d) (r + j)) := by
      funext i j; simp only [matSub, matAdd]; omega
    rw [hsub, matSum_mul_left]
    apply matSum_congr; intro j _
    exact matPow_add (cycloZ d) r j
  have hprod_sum_gen : ∀ s : Nat,
      matMul (matSum m (fun j => matPow (cycloZ d) j))
             (matSum s (fun i => matPow (cycloZ d) (i * m))) =
      matSum (s * m) (fun u => matPow (cycloZ d) u) := by
    intro s
    induction s with
    | zero => simp [matSum, matMul_zero_right]
    | succ s' ih =>
      rw [matSum, matMul_add_right, ih, Nat.succ_mul, matSum_split]
      congr 1
      rw [matSum_mul_right]
      apply matSum_congr; intro j _
      rw [← matPow_add, Nat.add_comm]
  have hprod_sum := hprod_sum_gen k
  have hkm : k * m = q * (d + 1) + 1 := by
    dsimp only [m]; rw [Nat.mul_comm]; omega
  have hsum_one : matSum (k * m) (fun u => matPow (cycloZ d) u) = matOne d := by
    rw [hkm, matSum, cycloZ_sum_mul_period, cycloZ_pow_mul_period]
    funext i j; simp [matAdd, matZero]
  have hzr : matMul (matPow (cycloZ d) r) (matPow (cycloZ d) (d + 1 - r)) = matOne d := by
    rw [← matPow_add]
    have hadd : r + (d + 1 - r) = d + 1 := by omega
    rw [hadd, cycloZ_pow_period]
  have hcomm_sum : ∀ (a : Nat) (s : Nat) (F : Nat → Nat),
      matMul (matPow (cycloZ d) a) (matSum s (fun j => matPow (cycloZ d) (F j))) =
      matMul (matSum s (fun j => matPow (cycloZ d) (F j))) (matPow (cycloZ d) a) := by
    intro a s F
    rw [matSum_mul_left, matSum_mul_right]
    apply matSum_congr; intro j _
    exact matPow_comm (cycloZ d) a (F j)
  have hleft : matMul diff beta = matOne d := by
    rw [hdiff]
    dsimp only [beta]
    calc
      matMul (matMul (matPow (cycloZ d) r) (matSum m (fun j => matPow (cycloZ d) j)))
             (matMul (matPow (cycloZ d) (d + 1 - r)) (matSum k (fun i => matPow (cycloZ d) (i * m))))
        = matMul (matPow (cycloZ d) r)
            (matMul (matMul (matSum m (fun j => matPow (cycloZ d) j)) (matPow (cycloZ d) (d + 1 - r)))
                    (matSum k (fun i => matPow (cycloZ d) (i * m)))) := by
            rw [matMul_assoc, matMul_assoc]
      _ = matMul (matPow (cycloZ d) r)
            (matMul (matMul (matPow (cycloZ d) (d + 1 - r)) (matSum m (fun j => matPow (cycloZ d) j)))
                    (matSum k (fun i => matPow (cycloZ d) (i * m)))) := by
            rw [← hcomm_sum (d + 1 - r) m (fun j => j)]
      _ = matMul (matMul (matPow (cycloZ d) r) (matPow (cycloZ d) (d + 1 - r)))
            (matMul (matSum m (fun j => matPow (cycloZ d) j))
                    (matSum k (fun i => matPow (cycloZ d) (i * m)))) := by
            rw [matMul_assoc, ← matMul_assoc (matPow (cycloZ d) r)]
      _ = matMul (matOne d) (matSum (k * m) (fun u => matPow (cycloZ d) u)) := by
            rw [hzr, hprod_sum]
      _ = matOne d := by rw [matMul_one_left, hsum_one]
  have hcomm_sums : ∀ (s1 s2 : Nat) (F1 F2 : Nat → Nat),
      matMul (matSum s1 (fun i => matPow (cycloZ d) (F1 i)))
             (matSum s2 (fun j => matPow (cycloZ d) (F2 j))) =
      matMul (matSum s2 (fun j => matPow (cycloZ d) (F2 j)))
             (matSum s1 (fun i => matPow (cycloZ d) (F1 i))) := by
    intro s1 s2 F1 F2
    induction s1 with
    | zero => simp [matSum, matMul_zero_left, matMul_zero_right]
    | succ s1' ih =>
      rw [matSum, matMul_add_left, matMul_add_right, ih, hcomm_sum (F1 s1') s2 F2]
  have hright : matMul beta diff = matOne d := by
    rw [hdiff]
    dsimp only [beta]
    calc
      matMul (matMul (matPow (cycloZ d) (d + 1 - r)) (matSum k (fun i => matPow (cycloZ d) (i * m))))
             (matMul (matPow (cycloZ d) r) (matSum m (fun j => matPow (cycloZ d) j)))
        = matMul (matPow (cycloZ d) (d + 1 - r))
            (matMul (matMul (matSum k (fun i => matPow (cycloZ d) (i * m))) (matPow (cycloZ d) r))
                    (matSum m (fun j => matPow (cycloZ d) j))) := by
            rw [matMul_assoc, matMul_assoc]
      _ = matMul (matPow (cycloZ d) (d + 1 - r))
            (matMul (matMul (matPow (cycloZ d) r) (matSum k (fun i => matPow (cycloZ d) (i * m))))
                    (matSum m (fun j => matPow (cycloZ d) j))) := by
            rw [← hcomm_sum r k (fun i => i * m)]
      _ = matMul (matMul (matPow (cycloZ d) (d + 1 - r)) (matPow (cycloZ d) r))
            (matMul (matSum k (fun i => matPow (cycloZ d) (i * m)))
                    (matSum m (fun j => matPow (cycloZ d) j))) := by
            rw [matMul_assoc, ← matMul_assoc (matPow (cycloZ d) (d + 1 - r))]
      _ = matMul (matMul (matPow (cycloZ d) r) (matPow (cycloZ d) (d + 1 - r)))
            (matMul (matSum m (fun j => matPow (cycloZ d) j))
                    (matSum k (fun i => matPow (cycloZ d) (i * m)))) := by
            rw [matPow_comm (cycloZ d) (d + 1 - r) r, hcomm_sums k m (fun i => i * m) (fun j => j)]
      _ = matOne d := by rw [hzr, hprod_sum, matMul_one_left, hsum_one]
  exact ⟨hleft, hright⟩

-- ============================================================================
-- PART II: Vandermonde Two-Sided Invertibility over Any Commutative Ring
-- ============================================================================

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} [CRing R]

def sub (a b : R) : R := CRing.add a (CRing.neg b)

def rpow (a : R) : Nat → R
  | 0 => CRing.one
  | k + 1 => CRing.mul (rpow a k) a

def rFinSum {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => CRing.zero
  | m + 1 => CRing.add (rFinSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))

theorem add_zero (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem neg_add (a : R) : CRing.add (CRing.neg a) a = CRing.zero := by
  rw [CRing.add_comm, CRing.add_neg]

theorem mul_one (a : R) : CRing.mul a CRing.one = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem right_distrib (a b c : R) :
    CRing.mul (CRing.add a b) c = CRing.add (CRing.mul a c) (CRing.mul b c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem mul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  have h : CRing.add (CRing.mul a CRing.zero) (CRing.mul a CRing.zero) =
           CRing.add (CRing.mul a CRing.zero) CRing.zero := by
    rw [← CRing.left_distrib, add_zero, add_zero]
  have h2 := congrArg (fun x => CRing.add (CRing.neg (CRing.mul a CRing.zero)) x) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, neg_add, CRing.zero_add, CRing.zero_add] at h2
  exact h2

theorem zero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  rw [CRing.mul_comm, mul_zero]

theorem neg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  have h : CRing.add (CRing.mul a b) (CRing.mul (CRing.neg a) b) = CRing.zero := by
    rw [← right_distrib, CRing.add_neg, zero_mul]
  have h2 := congrArg (fun x => CRing.add (CRing.neg (CRing.mul a b)) x) h
  rw [← CRing.add_assoc, neg_add, CRing.zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, neg_mul, CRing.mul_comm]

theorem sub_self (a : R) : sub a a = CRing.zero := CRing.add_neg a

theorem mul_sub (a b c : R) : CRing.mul a (sub b c) = sub (CRing.mul a b) (CRing.mul a c) := by
  simp only [sub]; rw [CRing.left_distrib, mul_neg]

theorem rFinSum_zero {n : Nat} : rFinSum (fun _ : Fin n => (CRing.zero : R)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp [rFinSum, ih, CRing.zero_add]

theorem rFinSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    rFinSum f = rFinSum g := by
  induction n with
  | zero => rfl
  | succ m ih => simp [rFinSum, h (Fin.last m), ih (fun i => h i.castSucc)]

theorem rFinSum_add {n : Nat} (f g : Fin n → R) :
    rFinSum (fun i => CRing.add (f i) (g i)) = CRing.add (rFinSum f) (rFinSum g) := by
  induction n with
  | zero => simp [rFinSum, CRing.zero_add]
  | succ m ih =>
    simp only [rFinSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [CRing.add_assoc, ← CRing.add_assoc (rFinSum (fun i : Fin m => g i.castSucc)),
        CRing.add_comm (rFinSum (fun i : Fin m => g i.castSucc)) (f (Fin.last m)),
        CRing.add_assoc, ← CRing.add_assoc]

theorem rFinSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    rFinSum (fun i => CRing.mul c (f i)) = CRing.mul c (rFinSum f) := by
  induction n with
  | zero => simp [rFinSum, mul_zero]
  | succ m ih => simp [rFinSum, ih, CRing.left_distrib]

theorem rFinSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    rFinSum (fun i => CRing.mul (f i) c) = CRing.mul (rFinSum f) c := by
  induction n with
  | zero => simp [rFinSum, zero_mul]
  | succ m ih => simp [rFinSum, ih, right_distrib]

theorem rFinSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    rFinSum (fun i => rFinSum (fun j => f i j)) = rFinSum (fun j => rFinSum (fun i => f i j)) := by
  induction m with
  | zero => simp [rFinSum, rFinSum_zero]
  | succ m ih =>
    simp only [rFinSum]
    rw [ih (fun i j => f i.castSucc j), ← rFinSum_add]

theorem rFinSum_single {n : Nat} (k : Fin n) (v : R) :
    rFinSum (fun i : Fin n => if i = k then v else CRing.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [rFinSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have h0 : rFinSum (fun i : Fin m => if i.castSucc = Fin.last m then v else CRing.zero) = CRing.zero := by
        rw [rFinSum_congr (g := fun _ => CRing.zero)]
        · exact rFinSum_zero
        · intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
          simp [hne]
      rw [h0]; simp [CRing.zero_add]
    · have hlt : k.val < m := by
        have := k.isLt; have hne : k.val ≠ m := fun he => hk (Fin.ext he); omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have h1 : rFinSum (fun i : Fin m => if i.castSucc = k then v else CRing.zero) = v := by
        rw [rFinSum_congr (g := fun i : Fin m => if i = k' then v else CRing.zero)]
        · exact ih k'
        · intro i
          apply ite_iff
          constructor
          · intro h; exact Fin.ext (by simpa [Fin.castSucc, k'] using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa [Fin.castSucc, k'] using congrArg Fin.val h)
      have hne_last : Fin.last m ≠ k := Ne.symm hk
      rw [h1]; simp [hne_last, add_zero]

theorem rFinSum_succ_first {m : Nat} (f : Fin (m + 1) → R) :
    rFinSum f = CRing.add (f 0) (rFinSum (fun i : Fin m => f i.succ)) := by
  induction m with
  | zero =>
    simp only [rFinSum, CRing.zero_add, add_zero]
    rfl
  | succ r ih =>
    change CRing.add (rFinSum (fun i : Fin (r + 1) => f i.castSucc)) (f (Fin.last (r + 1))) =
           CRing.add (f 0) (CRing.add (rFinSum (fun i : Fin r => f i.succ.castSucc)) (f (Fin.last r).succ))
    rw [ih (fun i : Fin (r + 1) => f i.castSucc), CRing.add_assoc]
    rfl

abbrev RMat (R : Type) (n : Nat) := Fin n → Fin n → R

def rMatOne (n : Nat) : RMat R n := fun i j => if i = j then CRing.one else CRing.zero

def rMatMul {n : Nat} (A B : RMat R n) : RMat R n :=
  fun i j => rFinSum (fun k => CRing.mul (A i k) (B k j))

theorem rMatMul_assoc {n : Nat} (A B C : RMat R n) :
    rMatMul (rMatMul A B) C = rMatMul A (rMatMul B C) := by
  funext i j; simp only [rMatMul]
  calc
    rFinSum (fun k => CRing.mul (rFinSum (fun l => CRing.mul (A i l) (B l k))) (C k j))
      = rFinSum (fun k => rFinSum (fun l => CRing.mul (CRing.mul (A i l) (B l k)) (C k j))) := by
          apply rFinSum_congr; intro k; rw [← rFinSum_mul_right]
    _ = rFinSum (fun l => rFinSum (fun k => CRing.mul (CRing.mul (A i l) (B l k)) (C k j))) := rFinSum_comm _
    _ = rFinSum (fun l => rFinSum (fun k => CRing.mul (A i l) (CRing.mul (B l k) (C k j)))) := by
          apply rFinSum_congr; intro l; apply rFinSum_congr; intro k; exact CRing.mul_assoc _ _ _
    _ = rFinSum (fun l => CRing.mul (A i l) (rFinSum (fun k => CRing.mul (B l k) (C k j)))) := by
          apply rFinSum_congr; intro l; exact rFinSum_mul_left _ _

theorem rMatMul_one_left {n : Nat} (A : RMat R n) : rMatMul (rMatOne n) A = A := by
  funext i j; simp only [rMatMul, rMatOne]
  rw [rFinSum_congr (g := fun k : Fin n => if k = i then A i j else CRing.zero)]
  · exact rFinSum_single i (A i j)
  · intro k
    by_cases h : k = i
    · subst h; simp [CRing.one_mul]
    · have h' : i ≠ k := Ne.symm h; simp [h, h', zero_mul]

def vandermonde {h : Nat} (a : Fin h → R) : RMat R h :=
  fun k i => rpow (a i) k.val

/-- Theorem 2 (Vandermonde Two-Sided Invertibility over Any Commutative Ring). -/
theorem vandermonde_invertible : ∀ (h : Nat) (a : Fin h → R),
    (∀ i j : Fin h, i.val < j.val → ∃ inv : R, CRing.mul (sub (a j) (a i)) inv = CRing.one) →
    ∃ U : RMat R h, rMatMul U (vandermonde a) = rMatOne h ∧ rMatMul (vandermonde a) U = rMatOne h := by
  intro h
  induction h with
  | zero =>
    intro a _
    exact ⟨rMatOne 0, by funext i; exact Fin.elim0 i, by funext i; exact Fin.elim0 i⟩
  | succ m ih =>
    intro a hdiff
    cases m with
    | zero =>
      refine ⟨rMatOne 1, ?_, ?_⟩
      · funext i j
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        subst hi; subst hj
        simp [rMatMul, rMatOne, vandermonde, rpow, rFinSum, CRing.zero_add, CRing.one_mul]
      · funext i j
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        subst hi; subst hj
        simp [rMatMul, rMatOne, vandermonde, rpow, rFinSum, CRing.zero_add, CRing.one_mul]
    | succ m' =>
      let a0 : R := a 0
      let aTail : Fin (m' + 1) → R := fun i => a i.succ
      have hdiff_tail : ∀ i j : Fin (m' + 1), i.val < j.val →
          ∃ inv : R, CRing.mul (sub (aTail j) (aTail i)) inv = CRing.one :=
        fun i j hij => hdiff i.succ j.succ (Nat.succ_lt_succ hij)
      obtain ⟨U0, hU0L, hU0R⟩ := ih aTail hdiff_tail
      have hinv0 : ∀ j : Fin (m' + 1), ∃ inv : R, CRing.mul (sub (aTail j) a0) inv = CRing.one :=
        fun j => hdiff 0 j.succ (Nat.zero_lt_succ j.val)
      let dInv : Fin (m' + 1) → R := fun j => Classical.choose (hinv0 j)
      have hdInv : ∀ j : Fin (m' + 1), CRing.mul (sub (aTail j) a0) (dInv j) = CRing.one :=
        fun j => Classical.choose_spec (hinv0 j)
      let E : RMat R (m' + 2) := fun i j =>
        if i = j then CRing.one
        else if i.val = j.val + 1 then CRing.neg a0
        else CRing.zero
      let EInv : RMat R (m' + 2) := fun i j =>
        if j.val ≤ i.val then rpow a0 (i.val - j.val) else CRing.zero
      have hEInv_E : rMatMul EInv E = rMatOne (m' + 2) := by
        funext i j
        simp only [rMatMul, E, EInv, rMatOne]
        by_cases hjlast : j.val + 1 = m' + 2
        · have hterm : ∀ k : Fin (m' + 2),
              CRing.mul (if k.val ≤ i.val then rpow a0 (i.val - k.val) else CRing.zero)
                        (if k = j then CRing.one else if k.val = j.val + 1 then CRing.neg a0 else CRing.zero) =
              if k = j then (if j.val ≤ i.val then rpow a0 (i.val - j.val) else CRing.zero) else CRing.zero := by
            intro k
            by_cases hkj : k = j
            · subst hkj; simp [mul_one]
            · have hne : k.val ≠ j.val + 1 := by have := k.isLt; omega
              simp [hkj, hne, mul_zero]
          rw [rFinSum_congr hterm, rFinSum_single]
          by_cases hij : i = j
          · subst hij; simp [rpow]
          · have hng : ¬ (j.val ≤ i.val) := by
              have := i.isLt; have : i.val ≠ j.val := fun hv => hij (Fin.ext hv); omega
            simp [hij, hng]
        · let jp1 : Fin (m' + 2) := ⟨j.val + 1, by have := j.isLt; omega⟩
          have hne_jp1 : jp1 ≠ j := by intro h; have := congrArg Fin.val h; dsimp [jp1] at this; omega
          have hsplit : ∀ k : Fin (m' + 2),
              CRing.mul (if k.val ≤ i.val then rpow a0 (i.val - k.val) else CRing.zero)
                        (if k = j then CRing.one else if k.val = j.val + 1 then CRing.neg a0 else CRing.zero) =
              CRing.add
                (if k = j then (if j.val ≤ i.val then rpow a0 (i.val - j.val) else CRing.zero) else CRing.zero)
                (if k = jp1 then (if jp1.val ≤ i.val then CRing.neg (CRing.mul (rpow a0 (i.val - jp1.val)) a0) else CRing.zero) else CRing.zero) := by
            intro k
            by_cases hkj : k = j
            · subst hkj
              have hnj : k ≠ jp1 := Ne.symm hne_jp1
              simp only [hnj, ↓reduceIte, mul_one, add_zero]
            · by_cases hkp : k = jp1
              · subst hkp
                have heq : jp1.val = j.val + 1 := rfl
                simp only [hkj, heq, ↓reduceIte, CRing.zero_add]
                by_cases hle : j.val + 1 ≤ i.val
                · simp [hle, mul_neg]
                · simp [hle, zero_mul]
              · have hne2 : k.val ≠ j.val + 1 := fun heq => hkp (Fin.ext heq)
                simp [hkj, hkp, hne2, mul_zero, CRing.zero_add]
          rw [rFinSum_congr hsplit, rFinSum_add, rFinSum_single, rFinSum_single]
          by_cases hij : i = j
          · subst hij
            have h1 : ¬ (jp1.val ≤ i.val) := by dsimp [jp1]; omega
            simp [h1, rpow, add_zero]
          · by_cases hji : j.val ≤ i.val
            · have hjp : jp1.val ≤ i.val := by
                have hne : j.val ≠ i.val := fun hv => hij (Fin.ext hv.symm); dsimp [jp1]; omega
              have hpow : rpow a0 (i.val - j.val) = CRing.mul (rpow a0 (i.val - jp1.val)) a0 := by
                have hexp : i.val - j.val = (i.val - jp1.val) + 1 := by dsimp [jp1]; omega
                rw [hexp, rpow]
              simp only [hij, hji, hjp, ↓reduceIte]
              rw [hpow, CRing.add_neg]
            · have hjp : ¬ (jp1.val ≤ i.val) := by dsimp [jp1]; omega
              simp [hij, hji, hjp, CRing.zero_add]
      let M := rMatMul E (vandermonde a)
      have hM0 : ∀ j : Fin (m' + 2), M 0 j = CRing.one := by
        intro j
        simp only [M, rMatMul, E, vandermonde]
        have hterm : ∀ k : Fin (m' + 2),
            CRing.mul (if (0 : Fin (m' + 2)) = k then CRing.one
                       else if (0 : Fin (m' + 2)).val = k.val + 1 then CRing.neg a0 else CRing.zero)
                      (rpow (a j) k.val) =
            if k = 0 then CRing.one else CRing.zero := by
          intro k
          by_cases hk : k = 0
          · subst hk; simp [rpow, CRing.one_mul]
          · have hk' : (0 : Fin (m' + 2)) ≠ k := Ne.symm hk
            have hne : (0 : Fin (m' + 2)).val ≠ k.val + 1 := by simp
            simp [hk, hk', zero_mul]
        rw [rFinSum_congr hterm, rFinSum_single]
      have hM_succ : ∀ (i : Fin (m' + 1)) (j : Fin (m' + 2)),
          M i.succ j = CRing.mul (rpow (a j) i.val) (sub (a j) a0) := by
        intro i j
        simp only [M, rMatMul, E, vandermonde]
        have hne : i.castSucc ≠ i.succ := by
          intro h; have := congrArg Fin.val h; simp [Fin.castSucc, Fin.succ] at this
        have hsplit : ∀ k : Fin (m' + 2),
            CRing.mul (if i.succ = k then CRing.one else if i.succ.val = k.val + 1 then CRing.neg a0 else CRing.zero)
                      (rpow (a j) k.val) =
            CRing.add
              (if k = i.succ then rpow (a j) (i.val + 1) else CRing.zero)
              (if k = i.castSucc then CRing.neg (CRing.mul a0 (rpow (a j) i.val)) else CRing.zero) := by
          intro k
          by_cases hks : k = i.succ
          · subst hks
            have hnc : i.succ ≠ i.castSucc := Ne.symm hne
            simp only [hnc, ↓reduceIte, CRing.one_mul, add_zero, Fin.val_succ]
          · have hsk : i.succ ≠ k := Ne.symm hks
            by_cases hkc : k = i.castSucc
            · subst hkc
              have heq : i.succ.val = i.castSucc.val + 1 := by simp
              simp only [hks, hsk, heq, ↓reduceIte, Fin.val_castSucc, neg_mul, CRing.zero_add]
            · have hne2 : i.succ.val ≠ k.val + 1 := fun heq =>
                hkc (Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc] at heq ⊢; omega))
              simp only [hsk, hne2, ↓reduceIte, zero_mul, CRing.zero_add, hks, hkc]
        rw [rFinSum_congr hsplit, rFinSum_add, rFinSum_single, rFinSum_single]
        rw [rpow, mul_sub, sub, CRing.mul_comm a0]
      let WInv : RMat R (m' + 1) := fun i k => CRing.mul (dInv i) (U0 i k)
      let rowTop : Fin (m' + 1) → R := fun k => CRing.neg (rFinSum (fun j : Fin (m' + 1) => WInv j k))
      let MInv : RMat R (m' + 2) := fun i j =>
        match i with
        | ⟨0, _⟩ =>
          match j with
          | ⟨0, _⟩ => CRing.one
          | ⟨j' + 1, hj⟩ => rowTop ⟨j', Nat.lt_of_succ_lt_succ hj⟩
        | ⟨i' + 1, hi⟩ =>
          match j with
          | ⟨0, _⟩ => CRing.zero
          | ⟨j' + 1, hj⟩ => WInv ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩
      have hW_LR : ∀ i j : Fin (m' + 1),
          rFinSum (fun k : Fin (m' + 1) => CRing.mul (WInv i k) (M k.succ j.succ)) =
            (if i = j then CRing.one else CRing.zero) := by
        intro i j
        have hstep : ∀ k : Fin (m' + 1),
            CRing.mul (WInv i k) (M k.succ j.succ) =
            CRing.mul (CRing.mul (dInv i) (sub (aTail j) a0)) (CRing.mul (U0 i k) (vandermonde aTail k j)) := by
          intro k
          rw [hM_succ k j.succ]
          dsimp only [WInv, vandermonde, aTail]
          rw [CRing.mul_assoc (dInv i), ← CRing.mul_assoc (U0 i k),
              CRing.mul_comm (CRing.mul (U0 i k) (rpow (a j.succ) k.val)) (sub (a j.succ) a0),
              ← CRing.mul_assoc (dInv i)]
        rw [rFinSum_congr hstep, rFinSum_mul_left]
        have hU0 := congrFun (congrFun hU0L i) j
        simp only [rMatMul, rMatOne] at hU0
        rw [hU0]
        by_cases hij : i = j
        · subst hij; simp [mul_one, CRing.mul_comm, hdInv i]
        · simp [hij, mul_zero]
      have hW_RL : ∀ i j : Fin (m' + 1),
          rFinSum (fun k : Fin (m' + 1) => CRing.mul (M i.succ k.succ) (WInv k j)) =
            (if i = j then CRing.one else CRing.zero) := by
        intro i j
        have hstep : ∀ k : Fin (m' + 1),
            CRing.mul (M i.succ k.succ) (WInv k j) =
            CRing.mul (vandermonde aTail i k) (U0 k j) := by
          intro k
          rw [hM_succ i k.succ]
          dsimp only [WInv, vandermonde, aTail]
          rw [CRing.mul_assoc, ← CRing.mul_assoc (sub (a k.succ) a0) (dInv k), hdInv k, CRing.one_mul]
        rw [rFinSum_congr hstep]
        have hU0 := congrFun (congrFun hU0R i) j
        simp only [rMatMul, rMatOne] at hU0
        exact hU0
      have hMInv_M : rMatMul MInv M = rMatOne (m' + 2) := by
        funext i j
        simp only [rMatMul, rMatOne]
        rw [rFinSum_succ_first]
        cases i using Fin.cases with
        | zero =>
          have h00 : MInv 0 0 = CRing.one := rfl
          rw [h00, hM0, CRing.one_mul]
          cases j using Fin.cases with
          | zero =>
            have hrest : rFinSum (fun k : Fin (m' + 1) => CRing.mul (MInv 0 k.succ) (M k.succ 0)) = CRing.zero := by
              rw [rFinSum_congr (g := fun _ => CRing.zero)]
              · exact rFinSum_zero
              · intro k
                rw [hM_succ k 0]
                change CRing.mul _ (CRing.mul (rpow a0 k.val) (sub a0 a0)) = CRing.zero
                rw [sub_self, mul_zero, mul_zero]
            rw [hrest, add_zero]; simp
          | succ j' =>
            have hrest : rFinSum (fun k : Fin (m' + 1) => CRing.mul (MInv 0 k.succ) (M k.succ j'.succ)) =
                CRing.neg CRing.one := by
              have h1 : ∀ k : Fin (m' + 1),
                  CRing.mul (MInv 0 k.succ) (M k.succ j'.succ) =
                  CRing.neg (rFinSum (fun l : Fin (m' + 1) => CRing.mul (WInv l k) (M k.succ j'.succ))) := by
                intro k
                change CRing.mul (rowTop k) (M k.succ j'.succ) = _
                dsimp only [rowTop]
                rw [neg_mul, ← rFinSum_mul_right]
              rw [rFinSum_congr h1]
              have hneg_sum : ∀ {n : Nat} (f : Fin n → R), rFinSum (fun i => CRing.neg (f i)) = CRing.neg (rFinSum f) := by
                intro n f
                induction n with
                | zero =>
                  have : CRing.add (CRing.zero : R) (CRing.neg CRing.zero) = CRing.zero := CRing.add_neg _
                  rw [CRing.zero_add] at this; exact this.symm
                | succ r ihr =>
                  simp only [rFinSum]
                  rw [ihr (fun i => f i.castSucc)]
                  have hsum : CRing.add (CRing.add (rFinSum (fun i : Fin r => f i.castSucc)) (f (Fin.last r)))
                                        (CRing.add (CRing.neg (rFinSum (fun i : Fin r => f i.castSucc))) (CRing.neg (f (Fin.last r)))) = CRing.zero := by
                    rw [CRing.add_assoc, ← CRing.add_assoc (f (Fin.last r)),
                        CRing.add_comm (f (Fin.last r)) (CRing.neg (rFinSum (fun i : Fin r => f i.castSucc))),
                        CRing.add_assoc, CRing.add_neg, add_zero, CRing.add_neg]
                  have h2 := congrArg (fun x => CRing.add (CRing.neg (CRing.add (rFinSum (fun i : Fin r => f i.castSucc)) (f (Fin.last r)))) x) hsum
                  rw [← CRing.add_assoc, neg_add, CRing.zero_add, add_zero] at h2
                  exact h2
              rw [hneg_sum, rFinSum_comm, rFinSum_congr (fun l => hW_LR l j'), rFinSum_single j' CRing.one]
            rw [hrest, CRing.add_neg]
            have hne : (0 : Fin (m' + 2)) ≠ j'.succ := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [hne]
        | succ i' =>
          have h0 : MInv i'.succ 0 = CRing.zero := rfl
          rw [h0, zero_mul, CRing.zero_add]
          cases j using Fin.cases with
          | zero =>
            have hrest : rFinSum (fun k : Fin (m' + 1) => CRing.mul (MInv i'.succ k.succ) (M k.succ 0)) = CRing.zero := by
              rw [rFinSum_congr (g := fun _ => CRing.zero)]
              · exact rFinSum_zero
              · intro k
                rw [hM_succ k 0]
                change CRing.mul _ (CRing.mul (rpow a0 k.val) (sub a0 a0)) = CRing.zero
                rw [sub_self, mul_zero, mul_zero]
            rw [hrest]
            have hne : i'.succ ≠ (0 : Fin (m' + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [hne]
          | succ j' =>
            change rFinSum (fun k : Fin (m' + 1) => CRing.mul (WInv i' k) (M k.succ j'.succ)) = _
            rw [hW_LR i' j']
            exact ite_iff ⟨fun h => by subst h; rfl, fun h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)⟩ CRing.one CRing.zero
      have hM_MInv : rMatMul M MInv = rMatOne (m' + 2) := by
        funext i j
        simp only [rMatMul, rMatOne]
        rw [rFinSum_succ_first]
        cases i using Fin.cases with
        | zero =>
          rw [hM0 0, CRing.one_mul]
          cases j using Fin.cases with
          | zero =>
            have h0 : MInv 0 0 = CRing.one := rfl
            rw [h0]
            have hrest : rFinSum (fun k : Fin (m' + 1) => CRing.mul (M 0 k.succ) (MInv k.succ 0)) = CRing.zero := by
              rw [rFinSum_congr (g := fun _ => CRing.zero)]
              · exact rFinSum_zero
              · intro k; change CRing.mul _ CRing.zero = CRing.zero; exact mul_zero _
            rw [hrest, add_zero]; simp
          | succ j' =>
            change CRing.add (rowTop j') (rFinSum (fun k : Fin (m' + 1) => CRing.mul (M 0 k.succ) (WInv k j'))) = _
            have hrest : rFinSum (fun k : Fin (m' + 1) => CRing.mul (M 0 k.succ) (WInv k j')) =
                rFinSum (fun k : Fin (m' + 1) => WInv k j') := by
              apply rFinSum_congr; intro k; rw [hM0 k.succ, CRing.one_mul]
            rw [hrest]; dsimp only [rowTop]; rw [neg_add]
            have hne : (0 : Fin (m' + 2)) ≠ j'.succ := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [hne]
        | succ i' =>
          have hMi0 : M i'.succ 0 = CRing.zero := by
            rw [hM_succ i' 0]
            change CRing.mul (rpow a0 i'.val) (sub a0 a0) = CRing.zero
            rw [sub_self, mul_zero]
          rw [hMi0, zero_mul, CRing.zero_add]
          cases j using Fin.cases with
          | zero =>
            have hrest : rFinSum (fun k : Fin (m' + 1) => CRing.mul (M i'.succ k.succ) (MInv k.succ 0)) = CRing.zero := by
              rw [rFinSum_congr (g := fun _ => CRing.zero)]
              · exact rFinSum_zero
              · intro k; change CRing.mul _ CRing.zero = CRing.zero; exact mul_zero _
            rw [hrest]
            have hne : i'.succ ≠ (0 : Fin (m' + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [hne]
          | succ j' =>
            change rFinSum (fun k : Fin (m' + 1) => CRing.mul (M i'.succ k.succ) (WInv k j')) = _
            rw [hW_RL i' j']
            exact ite_iff ⟨fun h => by subst h; rfl, fun h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)⟩ CRing.one CRing.zero
      refine ⟨rMatMul MInv E, ?_, ?_⟩
      · calc
          rMatMul (rMatMul MInv E) (vandermonde a)
            = rMatMul MInv M := rMatMul_assoc MInv E (vandermonde a)
          _ = rMatOne (m' + 2) := hMInv_M
      · calc
          rMatMul (vandermonde a) (rMatMul MInv E)
            = rMatMul (rMatMul (rMatOne (m' + 2)) (vandermonde a)) (rMatMul MInv E) := by rw [rMatMul_one_left]
          _ = rMatMul (rMatMul (rMatMul EInv E) (vandermonde a)) (rMatMul MInv E) := by rw [hEInv_E]
          _ = rMatMul (rMatMul EInv M) (rMatMul MInv E) := by rw [rMatMul_assoc EInv E (vandermonde a)]
          _ = rMatMul EInv (rMatMul M (rMatMul MInv E)) := by rw [rMatMul_assoc EInv M (rMatMul MInv E)]
          _ = rMatMul EInv (rMatMul (rMatMul M MInv) E) := by rw [rMatMul_assoc M MInv E]
          _ = rMatMul EInv E := by rw [hM_MInv, rMatMul_one_left]
          _ = rMatOne (m' + 2) := hEInv_E

end CRing

-- ============================================================================
-- PART IIb: Proposition 2.3 — Cyclotomic Vandermonde Unimodular Spreads
-- ============================================================================

def matNeg {n : Nat} (A : Mat n) : Mat n := fun i j => -(A i j)

theorem matMul_neg_left {n : Nat} (A B : Mat n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg]
  have h : ∀ {m : Nat} (f : Fin m → Int), finSum (fun k => -(f k)) = -(finSum f) := by
    intro m f
    induction m with
    | zero => simp [finSum]
    | succ r ih => simp only [finSum]; rw [ih]; omega
  rw [← h]
  apply finSum_congr; intro k; exact Int.neg_mul _ _

theorem matMul_neg_right {n : Nat} (A B : Mat n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg]
  have h : ∀ {m : Nat} (f : Fin m → Int), finSum (fun k => -(f k)) = -(finSum f) := by
    intro m f
    induction m with
    | zero => simp [finSum]
    | succ r ih => simp only [finSum]; rw [ih]; omega
  rw [← h]
  apply finSum_congr; intro k; exact Int.mul_neg _ _

/-- The commutative subring `Z[Z_d] ⊆ M_d(Z)` generated by `cycloZ d`. -/
inductive InSpanZ (d : Nat) : Mat d → Prop where
  | zero : InSpanZ d (matZero d)
  | one : InSpanZ d (matOne d)
  | gen : InSpanZ d (cycloZ d)
  | add {A B} : InSpanZ d A → InSpanZ d B → InSpanZ d (matAdd A B)
  | neg {A} : InSpanZ d A → InSpanZ d (matNeg A)
  | mul {A B} : InSpanZ d A → InSpanZ d B → InSpanZ d (matMul A B)

theorem InSpanZ.comm_Z {d : Nat} {A : Mat d} (hA : InSpanZ d A) :
    matMul A (cycloZ d) = matMul (cycloZ d) A := by
  induction hA with
  | zero => rw [matMul_zero_left, matMul_zero_right]
  | one => rw [matMul_one_left, matMul_one_right]
  | gen => rfl
  | add _ _ ihA ihB => rw [matMul_add_left, matMul_add_right, ihA, ihB]
  | neg _ ihA => rw [matMul_neg_left, matMul_neg_right, ihA]
  | mul _ _ ihA ihB =>
    calc
      matMul (matMul _ _) (cycloZ d)
        = matMul _ (matMul _ (cycloZ d)) := matMul_assoc _ _ _
      _ = matMul _ (matMul (cycloZ d) _) := by rw [ihB]
      _ = matMul (matMul _ (cycloZ d)) _ := (matMul_assoc _ _ _).symm
      _ = matMul (matMul (cycloZ d) _) _ := by rw [ihA]
      _ = matMul (cycloZ d) (matMul _ _) := matMul_assoc _ _ _

theorem InSpanZ.comm {d : Nat} {A B : Mat d} (hA : InSpanZ d A) (hB : InSpanZ d B) :
    matMul A B = matMul B A := by
  induction hA with
  | zero => rw [matMul_zero_left, matMul_zero_right]
  | one => rw [matMul_one_left, matMul_one_right]
  | gen => exact (hB.comm_Z).symm
  | add _ _ ihA ihB => rw [matMul_add_left, matMul_add_right, ihA, ihB]
  | neg _ ihA => rw [matMul_neg_left, matMul_neg_right, ihA]
  | mul _ _ ihA ihB =>
    calc
      matMul (matMul _ _) B
        = matMul _ (matMul _ B) := matMul_assoc _ _ _
      _ = matMul _ (matMul B _) := by rw [ihB]
      _ = matMul (matMul _ B) _ := (matMul_assoc _ _ _).symm
      _ = matMul (matMul B _) _ := by rw [ihA]
      _ = matMul B (matMul _ _) := matMul_assoc _ _ _

theorem InSpanZ.pow {d : Nat} {A : Mat d} (hA : InSpanZ d A) : ∀ k : Nat, InSpanZ d (matPow A k)
  | 0 => InSpanZ.one
  | k + 1 => InSpanZ.mul (hA.pow k) hA

theorem InSpanZ.sum {d : Nat} {F : Nat → Mat d} (hF : ∀ j, InSpanZ d (F j)) :
    ∀ k : Nat, InSpanZ d (matSum k F)
  | 0 => InSpanZ.zero
  | k + 1 => InSpanZ.add (InSpanZ.sum hF k) (hF k)

theorem InSpanZ.alpha (d r : Nat) : InSpanZ d (cycloAlpha d r) :=
  InSpanZ.sum (fun j => InSpanZ.gen.pow j) r

abbrev CycloSubring (d : Nat) := { M : Mat d // InSpanZ d M }

instance instCRingCycloSubring (d : Nat) : CRing (CycloSubring d) where
  zero := ⟨matZero d, InSpanZ.zero⟩
  one := ⟨matOne d, InSpanZ.one⟩
  add a b := ⟨matAdd a.val b.val, InSpanZ.add a.property b.property⟩
  neg a := ⟨matNeg a.val, InSpanZ.neg a.property⟩
  mul a b := ⟨matMul a.val b.val, InSpanZ.mul a.property b.property⟩
  add_assoc a b c := Subtype.ext (by funext i j; simp only [matAdd]; omega)
  add_comm a b := Subtype.ext (by funext i j; simp only [matAdd]; omega)
  zero_add a := Subtype.ext (by funext i j; simp only [matAdd, matZero]; omega)
  add_neg a := Subtype.ext (by funext i j; simp only [matAdd, matNeg, matZero]; omega)
  mul_assoc a b c := Subtype.ext (matMul_assoc a.val b.val c.val)
  mul_comm a b := Subtype.ext (InSpanZ.comm a.property b.property)
  one_mul a := Subtype.ext (matMul_one_left a.val)
  left_distrib a b c := Subtype.ext (matMul_add_right a.val b.val c.val)

theorem cycloSubring_rpow_val {d : Nat} (a : CycloSubring d) (k : Nat) :
    (CRing.rpow a k).val = matPow a.val k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change matMul (CRing.rpow a m).val a.val = matMul (matPow a.val m) a.val
    rw [ih]

theorem cycloSubring_rFinSum_val {d n : Nat} (f : Fin n → CycloSubring d) (i j : Fin d) :
    (CRing.rFinSum f).val i j = finSum (fun k => (f k).val i j) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change (CRing.rFinSum (fun k : Fin m => f k.castSucc)).val i j + (f (Fin.last m)).val i j =
           finSum (fun k : Fin m => (f k.castSucc).val i j) + (f (Fin.last m)).val i j
    rw [ih]

theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → Int) :
    finSum f = finSum (fun k : Fin n => f ⟨k.val, h ▸ k.isLt⟩) := by
  subst h; rfl

theorem finSum_add_split {a b : Nat} (f : Fin (a + b) → Int) :
    finSum f =
      finSum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [finSum, Int.add_zero]
    apply finSum_congr; intro i; rfl
  | succ b' ih =>
    change finSum (fun k : Fin (a + b') => f k.castSucc) + f (Fin.last (a + b')) =
      finSum (fun i : Fin a => f ⟨i.val, _⟩) +
      (finSum (fun j : Fin b' => f ⟨a + j.val, _⟩) + f ⟨a + b', _⟩)
    rw [ih (fun k : Fin (a + b') => f k.castSucc), Int.add_assoc]
    rfl

theorem finSum_mul_split {h d : Nat} (f : Fin (h * d) → Int) :
    finSum f = finSum (fun a : Fin h => finSum (fun b : Fin d =>
      f ⟨a.val * d + b.val, by
        have ha : a.val + 1 ≤ h := a.isLt
        have hb : b.val < d := b.isLt
        have hmul : (a.val + 1) * d ≤ h * d := Nat.mul_le_mul_right d ha
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega⟩)) := by
  induction h with
  | zero =>
    rw [finSum_cast (Nat.zero_mul d) f]; rfl
  | succ m ih =>
    have hmul_eq : (m + 1) * d = m * d + d := by rw [Nat.add_mul, Nat.one_mul]
    rw [finSum_cast hmul_eq f, finSum_add_split]
    have hfirst : finSum (fun i : Fin (m * d) =>
        f ⟨i.val, hmul_eq ▸ Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (m * d) d)⟩) =
        finSum (fun a : Fin m => finSum (fun b : Fin d =>
          f ⟨a.val * d + b.val, by
            have ha : a.val + 1 ≤ m := a.isLt
            have hb : b.val < d := b.isLt
            have hm : (a.val + 1) * d ≤ (m + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ_of_le ha)
            rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩)) := by
      rw [ih (fun i : Fin (m * d) => f ⟨i.val, hmul_eq ▸ Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (m * d) d)⟩)]
    rw [hfirst]
    rfl

/-- Flatten an `h × h` block matrix of `d × d` integer matrices into an `(h*d) × (h*d)` integer matrix. -/
def flattenBlock {h d : Nat} (hd : d ≥ 1) (B : Fin h → Fin h → Mat d) : Mat (h * d) :=
  fun i j =>
    B ⟨i.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm h d))⟩
      ⟨j.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm h d))⟩
      ⟨i.val % d, Nat.mod_lt _ hd⟩
      ⟨j.val % d, Nat.mod_lt _ hd⟩

theorem flattenBlock_one {h d : Nat} (hd : d ≥ 1) :
    flattenBlock hd (fun a b : Fin h => if a = b then matOne d else matZero d) = matOne (h * d) := by
  funext i j
  simp only [flattenBlock, matOne]
  by_cases hdiv : (⟨i.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm h d))⟩ : Fin h) =
                  ⟨j.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm h d))⟩
  · simp only [hdiv, ↓reduceIte]
    have hdiv_val : i.val / d = j.val / d := congrArg Fin.val hdiv
    apply ite_iff
    constructor
    · intro hmod
      have hmod_val : i.val % d = j.val % d := congrArg Fin.val hmod
      apply Fin.ext
      have hi := Nat.div_add_mod i.val d
      have hj := Nat.div_add_mod j.val d
      rw [hdiv_val, hmod_val] at hi
      omega
    · intro hij
      subst hij; rfl
  · simp only [hdiv, ↓reduceIte]
    have hne : i ≠ j := by
      intro hij; subst hij; exact hdiv rfl
    simp [hne, matZero]

theorem flattenBlock_rMatMul {h d : Nat} (hd : d ≥ 1)
    (A B : CRing.RMat (CycloSubring d) h) :
    matMul (flattenBlock hd (fun a b => (A a b).val))
           (flattenBlock hd (fun a b => (B a b).val)) =
    flattenBlock hd (fun a b => (CRing.rMatMul A B a b).val) := by
  funext i j
  simp only [matMul, flattenBlock, CRing.rMatMul]
  rw [finSum_mul_split, cycloSubring_rFinSum_val]
  apply finSum_congr; intro a
  change finSum (fun b : Fin d =>
      (A ⟨i.val / d, _⟩ ⟨(a.val * d + b.val) / d, _⟩).val ⟨i.val % d, _⟩ ⟨(a.val * d + b.val) % d, _⟩ *
      (B ⟨(a.val * d + b.val) / d, _⟩ ⟨j.val / d, _⟩).val ⟨(a.val * d + b.val) % d, _⟩ ⟨j.val % d, _⟩) =
    finSum (fun b : Fin d =>
      (A ⟨i.val / d, _⟩ a).val ⟨i.val % d, _⟩ b *
      (B a ⟨j.val / d, _⟩).val b ⟨j.val % d, _⟩)
  apply finSum_congr; intro b
  have hq : (a.val * d + b.val) / d = a.val := by
    rw [Nat.mul_comm a.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hr : (a.val * d + b.val) % d = b.val := by
    rw [Nat.mul_comm a.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hlt_hd : a.val * d + b.val < h * d := by
    have ha1 : a.val + 1 ≤ h := a.isLt
    have hm : (a.val + 1) * d ≤ h * d := Nat.mul_le_mul_right d ha1
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt (a.val * d)) hm
  have ha_eq : (⟨(a.val * d + b.val) / d,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt_hd (Nat.mul_comm h d))⟩ : Fin h) = a := Fin.ext hq
  have hb_eq : (⟨(a.val * d + b.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = b := Fin.ext hr
  rw [ha_eq, hb_eq]

/-- Proposition 2.3 (Cyclotomic Vandermonde Unimodular Spread in `M_{hd}(Z)`):
    For any `d >= 1` (`p = d + 1`), `h >= 1`, and strictly increasing `0 <= r_0 < ... < r_{h-1} < d + 1`
    whose pairwise differences are coprime to `d + 1` (automatic whenever `p = d + 1` is prime),
    the flattened `(hd) × (hd)` integer Vandermonde block matrix `L` has a two-sided integer inverse `LInv`. -/
theorem cyclotomic_vandermonde_unimodular (d h : Nat) (hd : d ≥ 1)
    (r : Fin h → Nat)
    (hr_inc : ∀ i j : Fin h, i.val < j.val → r i < r j)
    (hr_lt : ∀ i : Fin h, r i < d + 1)
    (hinv : ∀ i j : Fin h, i.val < j.val → ∃ k q : Nat, (r j - r i) * k = 1 + q * (d + 1)) :
    let L : Mat (h * d) := flattenBlock hd (fun a b => matPow (cycloAlpha d (r b)) a.val)
    ∃ LInv : Mat (h * d), matMul L LInv = matOne (h * d) ∧ matMul LInv L = matOne (h * d) := by
  intro L
  let a : Fin h → CycloSubring d := fun b => ⟨cycloAlpha d (r b), InSpanZ.alpha d (r b)⟩
  have hunit : ∀ i j : Fin h, i.val < j.val →
      ∃ u : CycloSubring d, CRing.mul (CRing.sub (a j) (a i)) u = CRing.one := by
    intro i j hij
    obtain ⟨k, q, hmk⟩ := hinv i j hij
    let beta : Mat d := matMul (matPow (cycloZ d) (d + 1 - r i))
                          (matSum k (fun t => matPow (cycloZ d) (t * (r j - r i))))
    have hbeta_in : InSpanZ d beta :=
      InSpanZ.mul (InSpanZ.gen.pow _) (InSpanZ.sum (fun t => InSpanZ.gen.pow _) k)
    refine ⟨⟨beta, hbeta_in⟩, Subtype.ext ?_⟩
    have hdiff_eq : (CRing.sub (a j) (a i)).val = matSub (cycloAlpha d (r j)) (cycloAlpha d (r i)) := by
      funext x y; simp only [CRing.sub, CRing.add, CRing.neg, matAdd, matNeg, matSub, a]; omega
    change matMul (CRing.sub (a j) (a i)).val beta = matOne d
    rw [hdiff_eq]
    exact (cyclotomic_unit_diff d (r i) (r j) k q (hr_inc i j hij) (hr_lt j) hmk).1
  obtain ⟨VInv, hL_inv, hR_inv⟩ := CRing.vandermonde_invertible h a hunit
  have hL_eq : L = flattenBlock hd (fun x y => (CRing.vandermonde a x y).val) := by
    funext i j
    simp only [L, flattenBlock, CRing.vandermonde]
    rw [cycloSubring_rpow_val]
  refine ⟨flattenBlock hd (fun x y => (VInv x y).val), ?_, ?_⟩
  · rw [hL_eq, flattenBlock_rMatMul, hR_inv]
    have hone : flattenBlock hd (fun x y => (CRing.rMatOne (R := CycloSubring d) h x y).val) =
        flattenBlock hd (fun x y : Fin h => if x = y then matOne d else matZero d) := by
      funext i j; simp only [flattenBlock, CRing.rMatOne]; split <;> rfl
    rw [hone, flattenBlock_one]
  · rw [hL_eq, flattenBlock_rMatMul, hL_inv]
    have hone : flattenBlock hd (fun x y => (CRing.rMatOne (R := CycloSubring d) h x y).val) =
        flattenBlock hd (fun x y : Fin h => if x = y then matOne d else matZero d) := by
      funext i j; simp only [flattenBlock, CRing.rMatOne]; split <;> rfl
    rw [hone, flattenBlock_one]

-- ============================================================================
-- PART III: Exact Integer Base-t Carry Reduction Lemma
-- ============================================================================

def shiftN (n : Nat) : Mat n :=
  fun i j => if i.val = j.val + 1 then 1 else 0

def matAt (n : Nat) (t : Int) : Mat n :=
  matSub (matScale t (matOne n)) (shiftN n)

def matPt (n : Nat) (t : Int) : Mat n :=
  fun i j => if j.val ≤ i.val then t ^ (n - 1 - (i.val - j.val)) else 0

theorem int_pow_pos (t : Int) (ht : t ≥ 1) (n : Nat) : t ^ n > 0 := by
  induction n with
  | zero => simp
  | succ r ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by omega)

theorem matAt_mul_matPt (n : Nat) (t : Int) :
    matMul (matAt n t) (matPt n t) = matScale (t ^ n) (matOne n) := by
  funext i j
  simp only [matMul, matAt, matSub, matScale, matOne, shiftN, matPt]
  by_cases hi0 : i.val = 0
  · have hterm : ∀ k : Fin n,
        (t * (if i = k then (1 : Int) else 0) - (if i.val = k.val + 1 then 1 else 0)) *
        (if j.val ≤ k.val then t ^ (n - 1 - (k.val - j.val)) else 0) =
        if k = i then (if j.val ≤ i.val then t * t ^ (n - 1 - (i.val - j.val)) else 0) else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; have hne : k.val ≠ k.val + 1 := by omega
        simp only [hne, ↓reduceIte, Int.mul_one, Int.sub_zero]; split <;> simp
      · have hik : i ≠ k := Ne.symm hki; have hne : i.val ≠ k.val + 1 := by omega
        simp only [hki, hik, hne, ↓reduceIte, Int.mul_zero, Int.sub_zero, Int.zero_mul]
    rw [finSum_congr hterm, finSum_single]
    by_cases hij : i = j
    · subst hij
      have hnpos : n ≥ 1 := by have := i.isLt; omega
      have hexp : (n - 1 - (i.val - i.val)).succ = n := by omega
      simp only [Nat.le_refl, ↓reduceIte, Int.mul_one]
      rw [Int.mul_comm, ← Int.pow_succ, hexp]
    · have hng : ¬ (j.val ≤ i.val) := by
        have hne : j.val ≠ i.val := fun hv => hij (Fin.ext hv.symm); omega
      simp [hij, hng]
  · let im1 : Fin n := ⟨i.val - 1, by omega⟩
    have hne_im1 : im1 ≠ i := by intro h; have := congrArg Fin.val h; dsimp [im1] at this; omega
    have hsplit : ∀ k : Fin n,
        (t * (if i = k then (1 : Int) else 0) - (if i.val = k.val + 1 then 1 else 0)) *
        (if j.val ≤ k.val then t ^ (n - 1 - (k.val - j.val)) else 0) =
        (if k = i then (if j.val ≤ i.val then t * t ^ (n - 1 - (i.val - j.val)) else 0) else 0) +
        (if k = im1 then (if j.val ≤ im1.val then -(t ^ (n - 1 - (im1.val - j.val))) else 0) else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have hni : k ≠ im1 := Ne.symm hne_im1
        have hne1 : k.val ≠ k.val + 1 := by omega
        simp only [hni, hne1, ↓reduceIte, Int.mul_one, Int.sub_zero, Int.add_zero]
        split <;> simp
      · have hik : i ≠ k := Ne.symm hki
        by_cases hkm : k = im1
        · subst hkm
          have heq : i.val = im1.val + 1 := by dsimp [im1]; omega
          simp only [hki, hik, heq, ↓reduceIte, Int.mul_zero, Int.zero_sub, Int.zero_add]
          split <;> simp
        · have hne2 : i.val ≠ k.val + 1 := fun heq => hkm (Fin.ext (by dsimp [im1]; omega))
          simp [hki, hik, hkm, hne2]
    rw [finSum_congr hsplit, finSum_add, finSum_single, finSum_single]
    by_cases hij : i = j
    · subst hij
      have h1 : ¬ (i.val ≤ im1.val) := by dsimp [im1]; omega
      have hnpos : n ≥ 1 := by have := i.isLt; omega
      have hexp : (n - 1 - (i.val - i.val)).succ = n := by omega
      simp only [Nat.le_refl, h1, ↓reduceIte, Int.add_zero, Int.mul_one]
      rw [Int.mul_comm, ← Int.pow_succ, hexp]
    · by_cases hji : j.val ≤ i.val
      · have hjim : j.val ≤ im1.val := by
          have hne : j.val ≠ i.val := fun hv => hij (Fin.ext hv.symm); dsimp [im1]; omega
        have hi_lt : i.val < n := i.isLt
        have hexp : (n - 1 - (i.val - j.val)).succ = n - 1 - (im1.val - j.val) := by dsimp [im1]; omega
        simp only [hij, hji, hjim, ↓reduceIte, Int.mul_zero]
        rw [Int.mul_comm t, ← Int.pow_succ, hexp]; omega
      · have hjim : ¬ (j.val ≤ im1.val) := by dsimp [im1]; omega
        simp [hij, hji, hjim]

def piEval {n : Nat} (t : Int) (x : Fin n → Int) : Int :=
  finSum (fun m : Fin n => x m * t ^ m.val)

theorem piEval_matAt_dvd (n : Nat) (t : Int) (z : Fin n → Int) :
    (t ^ n) ∣ piEval t (matVec (matAt n t) z) := by
  have hvec : ∀ m : Fin n,
      matVec (matAt n t) z m =
      t * z m - (if hm : m.val = 0 then (0 : Int) else z ⟨m.val - 1, by omega⟩) := by
    intro m
    simp only [matVec, matAt, matSub, matScale, matOne, shiftN]
    by_cases hm0 : m.val = 0
    · have hterm : ∀ j : Fin n,
          (t * (if m = j then (1 : Int) else 0) - (if m.val = j.val + 1 then 1 else 0)) * z j =
          if j = m then t * z m else 0 := by
        intro j
        by_cases hjm : j = m
        · subst hjm; have hne : j.val ≠ j.val + 1 := by omega
          simp only [hne, ↓reduceIte, Int.mul_one, Int.sub_zero]
        · have hmj : m ≠ j := Ne.symm hjm; have hne : m.val ≠ j.val + 1 := by omega
          simp only [hjm, hmj, hne, ↓reduceIte, Int.mul_zero, Int.sub_zero, Int.zero_mul]
      rw [finSum_congr hterm, finSum_single]; simp [hm0]
    · let mm1 : Fin n := ⟨m.val - 1, by omega⟩
      have hne_mm1 : mm1 ≠ m := by intro h; have := congrArg Fin.val h; dsimp [mm1] at this; omega
      have hsplit : ∀ j : Fin n,
          (t * (if m = j then (1 : Int) else 0) - (if m.val = j.val + 1 then 1 else 0)) * z j =
          (if j = m then t * z m else 0) + (if j = mm1 then -z mm1 else 0) := by
        intro j
        by_cases hjm : j = m
        · subst hjm
          have hnm : j ≠ mm1 := Ne.symm hne_mm1
          simp [hnm]
        · have hmj : m ≠ j := Ne.symm hjm
          by_cases hjm1 : j = mm1
          · subst hjm1
            have heq : m.val = mm1.val + 1 := by dsimp [mm1]; omega
            simp [hjm, hmj, heq]
          · have hne2 : m.val ≠ j.val + 1 := fun heq => hjm1 (Fin.ext (by dsimp [mm1]; omega))
            simp [hjm, hmj, hjm1, hne2]
      rw [finSum_congr hsplit, finSum_add, finSum_single, finSum_single]
      simp only [hm0, ↓reduceDIte]; dsimp only [mm1]; omega
  have htel : ∀ k : Nat, (hk : k ≤ n) →
      natSum k (fun m =>
        if hm : m < n then
          (t * z ⟨m, hm⟩ - (if hm0 : m = 0 then (0 : Int) else z ⟨m - 1, by omega⟩)) * t ^ m
        else 0) =
      if hk0 : k = 0 then 0 else z ⟨k - 1, by omega⟩ * t ^ k := by
    intro k hk
    induction k with
    | zero => simp [natSum]
    | succ r ih =>
      simp only [natSum]
      have hr : r < n := Nat.lt_of_succ_le hk
      rw [ih (Nat.le_of_lt hr)]
      simp only [hr, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      cases r with
      | zero => simp [Int.pow_succ]; rw [Int.mul_comm]
      | succ r' =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        rw [Int.sub_mul]
        have hmul : t * z ⟨r' + 1, hr⟩ * t ^ (r' + 1) = z ⟨r' + 1, hr⟩ * t ^ (r' + 1 + 1) := by
          rw [Int.pow_succ t (r' + 1), Int.mul_comm t (z ⟨r' + 1, hr⟩), Int.mul_assoc, Int.mul_comm t (t ^ (r' + 1))]
        omega
  have hfin_eq_nat : ∀ (m : Nat) (f : Fin m → Int),
      finSum f = natSum m (fun k => if hk : k < m then f ⟨k, hk⟩ else 0) := by
    intro m f
    induction m with
    | zero => rfl
    | succ r ih =>
      simp only [finSum, natSum, Nat.lt_succ_self, ↓reduceDIte]
      rw [ih (fun i => f i.castSucc)]
      congr 1
      apply natSum_congr; intro k hk
      have hk' : k < r + 1 := Nat.lt_succ_of_lt hk
      simp [hk, hk', Fin.castSucc]
  simp only [piEval]
  rw [finSum_congr (fun m => congrArg (· * t ^ m.val) (hvec m)), hfin_eq_nat, htel n (Nat.le_refl n)]
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceDIte]
    exact ⟨z ⟨n - 1, by omega⟩, Int.mul_comm _ _⟩

def rowAbsSum {n : Nat} (M : Mat n) (i : Fin n) : Int :=
  finSum (fun j : Fin n => ((M i j).natAbs : Int))

theorem rowAbsSum_nonneg {n : Nat} (M : Mat n) (i : Fin n) : 0 ≤ rowAbsSum M i := by
  dsimp only [rowAbsSum]
  rw [← finSum_zero (n := n)]
  apply finSum_le; intro j; exact Int.natCast_nonneg _

/-- Theorem 3 (Universal Exact-Integer Base-`t` Carry Reduction Lemma). -/
theorem base_t_carry_reduction (n : Nat) (hn : n ≥ 1) (t : Int) (ht : t ≥ 1)
    (L Linv : Mat n) (hLL : matMul L Linv = matOne n) (hLL' : matMul Linv L = matOne n)
    (C : Int) (hC : ∀ i : Fin n, rowAbsSum (matMul (matMul Linv (shiftN n)) L) i ≤ C)
    (y : Int) :
    ∃ w : Fin n → Int,
      (t ^ n) ∣ (piEval t (matVec L w) - y) ∧
      ∀ i : Fin n, -C ≤ w i ∧ w i ≤ t + C - 1 := by
  let M := matMul (matMul Linv (shiftN n)) L
  let B := matMul (matMul Linv (matAt n t)) L
  let Qt := matMul (matMul Linv (matPt n t)) L
  let T : Int := t ^ n
  have hTpos : T > 0 := int_pow_pos t ht n
  have hB_eq : B = matSub (matScale t (matOne n)) M := by
    dsimp only [B, M, matAt]
    rw [matMul_sub_right, matMul_sub_left, matMul_scale_right, matMul_one_right,
        matMul_scale_left, hLL']
  have hB_Qt : matMul B Qt = matScale T (matOne n) := by
    dsimp only [B, Qt, T]
    calc
      matMul (matMul (matMul Linv (matAt n t)) L) (matMul (matMul Linv (matPt n t)) L)
        = matMul (matMul Linv (matAt n t)) (matMul L (matMul (matMul Linv (matPt n t)) L)) :=
            matMul_assoc _ _ _
      _ = matMul (matMul Linv (matAt n t)) (matMul (matMul (matMul L Linv) (matPt n t)) L) := by
            congr 1; rw [← matMul_assoc L (matMul Linv (matPt n t)) L, ← matMul_assoc L Linv (matPt n t)]
      _ = matMul (matMul Linv (matAt n t)) (matMul (matPt n t) L) := by
            rw [hLL, matMul_one_left]
      _ = matMul (matMul Linv (matMul (matAt n t) (matPt n t))) L := by
            rw [← matMul_assoc, matMul_assoc Linv (matAt n t)]
      _ = matMul (matMul Linv (matScale (t ^ n) (matOne n))) L := by rw [matAt_mul_matPt]
      _ = matScale (t ^ n) (matOne n) := by
            rw [matMul_scale_right, matMul_one_right, matMul_scale_left, hLL']
  let v : Fin n → Int := fun i => if i.val = 0 then y else 0
  have hpi_v : piEval t v = y := by
    simp only [piEval, v]
    have hterm : ∀ m : Fin n, (if m.val = 0 then y else 0) * t ^ m.val =
        if m.val = (⟨0, hn⟩ : Fin n).val then y else 0 := by
      intro m; by_cases hm : m.val = 0 <;> simp [hm]
    rw [finSum_congr hterm]
    exact finSum_single_eq_val ⟨0, hn⟩ y
  let Linv_v : Fin n → Int := matVec Linv v
  let u : Fin n → Int := matVec Qt Linv_v
  let q : Fin n → Int := fun j => u j / T
  let r : Fin n → Int := fun j => u j % T
  have hqr : ∀ j : Fin n, T * q j + r j = u j := fun j => Int.mul_ediv_add_emod (u j) T
  have hr_ge : ∀ j : Fin n, 0 ≤ r j := fun j => Int.emod_nonneg (u j) (Int.ne_of_gt hTpos)
  have hr_lt : ∀ j : Fin n, r j < T := fun j => Int.emod_lt_of_pos (u j) hTpos
  let w : Fin n → Int := fun i => Linv_v i - matVec B q i
  refine ⟨w, ?_, ?_⟩
  · have hLw : matVec L w = fun i => v i - matVec (matAt n t) (matVec L q) i := by
      rw [matVec_sub L Linv_v (matVec B q)]
      have h2 : matVec L Linv_v = v := by dsimp only [Linv_v]; rw [← matVec_mul, hLL, matVec_one]
      have h3 : matVec L (matVec B q) = matVec (matAt n t) (matVec L q) := by
        dsimp only [B]
        rw [← matVec_mul, ← matVec_mul, ← matMul_assoc, ← matMul_assoc, hLL, matMul_one_left, matVec_mul]
      rw [h2, h3]
    have hpi_sub : piEval t (matVec L w) - y = -piEval t (matVec (matAt n t) (matVec L q)) := by
      rw [hLw, ← hpi_v]; simp only [piEval]
      have : finSum (fun m : Fin n => (v m - matVec (matAt n t) (matVec L q) m) * t ^ m.val) =
             finSum (fun m : Fin n => v m * t ^ m.val) -
             finSum (fun m : Fin n => matVec (matAt n t) (matVec L q) m * t ^ m.val) := by
        rw [← finSum_sub]; apply finSum_congr; intro m; exact Int.sub_mul _ _ _
      rw [this]; omega
    rw [hpi_sub]
    obtain ⟨c, hc⟩ := piEval_matAt_dvd n t (matVec L q)
    exact ⟨-c, by rw [hc, Int.mul_neg]⟩
  · have hTw : ∀ i : Fin n, T * w i = t * r i - matVec M r i := by
      intro i
      have h1 : T * w i = T * Linv_v i - matVec B (fun j => T * q j) i := by
        dsimp only [w]; rw [Int.mul_sub, matVec_scale]
      have h2 : T * Linv_v i = matVec B u i := by
        have hsc : matVec (matScale T (matOne n)) Linv_v i = T * Linv_v i := by
          simp only [matVec, matScale, matOne]
          rw [finSum_congr (g := fun j : Fin n => if j = i then T * Linv_v i else 0)]
          · exact finSum_single i (T * Linv_v i)
          · intro j
            by_cases hji : j = i
            · subst hji; simp
            · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
        rw [← hsc, ← hB_Qt, matVec_mul]
      rw [h1, h2]
      have h3 : matVec B u i - matVec B (fun j => T * q j) i = matVec B r i := by
        have hsub := congrFun (matVec_sub B u (fun j => T * q j)) i
        rw [← hsub]
        have hur : (fun j : Fin n => u j - T * q j) = r := by funext j; have := hqr j; omega
        rw [hur]
      rw [h3, hB_eq]
      simp only [matVec, matSub, matScale, matOne]
      rw [finSum_congr (g := fun j : Fin n => (t * (if i = j then (1 : Int) else 0)) * r j - M i j * r j)]
      · rw [finSum_sub]; congr 1
        rw [finSum_congr (g := fun j : Fin n => if j = i then t * r i else 0)]
        · exact finSum_single i (t * r i)
        · intro j
          by_cases hji : j = i
          · subst hji; simp
          · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
      · intro j; exact Int.sub_mul _ _ _
    intro i
    have hMr_lo : -(rowAbsSum M i * (T - 1)) ≤ matVec M r i := by
      dsimp only [matVec, rowAbsSum]
      rw [← finSum_mul_right, ← finSum_neg]
      apply finSum_le; intro j
      have hr0 := hr_ge j
      have hr1 : r j ≤ T - 1 := by have := hr_lt j; omega
      have hnn : (0 : Int) ≤ ((M i j).natAbs : Int) := Int.natCast_nonneg _
      have habs : -((M i j).natAbs : Int) ≤ M i j := by
        cases M i j with
        | ofNat a => simp
        | negSucc a => simp [Int.natAbs]; omega
      have h1 : ((M i j).natAbs : Int) * r j ≤ ((M i j).natAbs : Int) * (T - 1) :=
        Int.mul_le_mul_of_nonneg_left hr1 hnn
      have h2 : (-((M i j).natAbs : Int)) * r j ≤ M i j * r j :=
        Int.mul_le_mul_of_nonneg_right habs hr0
      rw [Int.neg_mul] at h2
      omega
    have hMr_hi : matVec M r i ≤ rowAbsSum M i * (T - 1) := by
      dsimp only [matVec, rowAbsSum]
      rw [← finSum_mul_right]
      apply finSum_le; intro j
      have hr0 := hr_ge j
      have hr1 : r j ≤ T - 1 := by have := hr_lt j; omega
      have hnn : (0 : Int) ≤ ((M i j).natAbs : Int) := Int.natCast_nonneg _
      have habs : M i j ≤ ((M i j).natAbs : Int) := by
        cases M i j with
        | ofNat a => simp
        | negSucc a => simp [Int.natAbs]; omega
      have h1 : M i j * r j ≤ ((M i j).natAbs : Int) * r j :=
        Int.mul_le_mul_of_nonneg_right habs hr0
      have h2 : ((M i j).natAbs : Int) * r j ≤ ((M i j).natAbs : Int) * (T - 1) :=
        Int.mul_le_mul_of_nonneg_left hr1 hnn
      omega
    have hCi : rowAbsSum M i ≤ C := hC i
    have hTm1 : 0 ≤ T - 1 := by omega
    have hCmul : rowAbsSum M i * (T - 1) ≤ C * (T - 1) :=
      Int.mul_le_mul_of_nonneg_right hCi hTm1
    have hTw_i := hTw i
    have hri0 : 0 ≤ t * r i := Int.mul_nonneg (by omega) (hr_ge i)
    have hri1 : t * r i ≤ t * (T - 1) := Int.mul_le_mul_of_nonneg_left (by have := hr_lt i; omega) (by omega)
    constructor
    · have hlo : T * (-C) ≤ T * w i := by
        have h1 : T * (-C) = -(C * T) := by rw [Int.mul_neg, Int.mul_comm]
        have h2 : C * (T - 1) = C * T - C := by rw [Int.mul_sub, Int.mul_one]
        have hC_nn : 0 ≤ C := Int.le_trans (rowAbsSum_nonneg M i) hCi
        omega
      exact Classical.byContradiction fun hlt => by
        have h1 : w i ≤ -C - 1 := by omega
        have h2 : T * w i ≤ T * (-C - 1) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
        rw [Int.mul_sub T (-C) 1, Int.mul_one] at h2
        omega
    · have hhi : T * w i < T * (t + C) := by
        have h1 : t * (T - 1) = t * T - t := by rw [Int.mul_sub, Int.mul_one]
        have h2 : C * (T - 1) = C * T - C := by rw [Int.mul_sub, Int.mul_one]
        have h3 : T * (t + C) = t * T + C * T := by rw [Int.mul_add, Int.mul_comm T t, Int.mul_comm T C]
        have hC_nn : 0 ≤ C := Int.le_trans (rowAbsSum_nonneg M i) hCi
        omega
      exact Classical.byContradiction fun hgt => by
        have h1 : t + C ≤ w i := by omega
        have h2 : T * (t + C) ≤ T * w i := Int.mul_le_mul_of_nonneg_left h1 (by omega)
        omega

-- ============================================================================
-- PART IV: Bezout Identity & CRT Amplification Theorem
-- ============================================================================

/-- Pure Lean 4 proof of Bezout's identity for all `a, b : Nat`. -/
theorem bezout (a b : Nat) : ∃ u v : Int, (a : Int) * u + (b : Int) * v = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero => exact ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
    | succ b' =>
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      obtain ⟨u, v, huv⟩ := ih (a % (b' + 1)) hlt (b' + 1)
      refine ⟨v, u - ((a / (b' + 1) : Nat) : Int) * v, ?_⟩
      have hgcd : Nat.gcd (b' + 1) (a % (b' + 1)) = Nat.gcd a (b' + 1) := by
        rw [Nat.gcd_comm (b' + 1) (a % (b' + 1)), ← Nat.gcd_rec, Nat.gcd_comm]
      rw [← hgcd, ← huv]
      have hdm : ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) + ((a % (b' + 1) : Nat) : Int) = (a : Int) := by
        have := Nat.div_add_mod a (b' + 1)
        exact_mod_cast this
      rw [Int.mul_sub, ← Int.mul_assoc]
      have hcomm : ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) * v =
          ((a : Int) - ((a % (b' + 1) : Nat) : Int)) * v := by
        congr 1; omega
      rw [hcomm, Int.sub_mul]
      omega

theorem crt_int_exists (w T : Nat) (hcop : Nat.Coprime w T) (a b : Int) :
    ∃ z : Int, (w : Int) ∣ (z - a) ∧ (T : Int) ∣ (z - b) := by
  obtain ⟨u, v, huv⟩ := bezout w T
  rw [hcop.gcd_eq_one] at huv
  refine ⟨a * ((T : Int) * v) + b * ((w : Int) * u), ?_, ?_⟩
  · refine ⟨(b - a) * u, ?_⟩
    have h1 : (T : Int) * v = 1 - (w : Int) * u := by omega
    rw [h1, Int.mul_sub, Int.mul_one, Int.sub_mul]
    have h2 : b * ((w : Int) * u) = (w : Int) * (b * u) := by
      rw [← Int.mul_assoc, Int.mul_comm b w, Int.mul_assoc]
    have h3 : a * ((w : Int) * u) = (w : Int) * (a * u) := by
      rw [← Int.mul_assoc, Int.mul_comm a w, Int.mul_assoc]
    rw [h2, h3, Int.mul_sub]; omega
  · refine ⟨(a - b) * v, ?_⟩
    have h1 : (w : Int) * u = 1 - (T : Int) * v := by omega
    rw [h1, Int.mul_sub, Int.mul_one, Int.sub_mul]
    have h2 : a * ((T : Int) * v) = (T : Int) * (a * v) := by
      rw [← Int.mul_assoc, Int.mul_comm a T, Int.mul_assoc]
    have h3 : b * ((T : Int) * v) = (T : Int) * (b * v) := by
      rw [← Int.mul_assoc, Int.mul_comm b T, Int.mul_assoc]
    rw [h2, h3, Int.mul_sub]; omega

theorem coprime_mul_dvd {w T : Nat} (hcop : Nat.Coprime w T) {x : Int}
    (hw : (w : Int) ∣ x) (hT : (T : Int) ∣ x) : ((w * T : Nat) : Int) ∣ x := by
  obtain ⟨k1, hk1⟩ := hw
  obtain ⟨k2, hk2⟩ := hT
  obtain ⟨u, v, huv⟩ := bezout w T
  rw [hcop.gcd_eq_one] at huv
  refine ⟨k2 * u + k1 * v, ?_⟩
  have hx : x = x * ((w : Int) * u) + x * ((T : Int) * v) := by
    rw [← Int.mul_add, huv]; simp
  rw [Int.natCast_mul, Int.mul_add]
  have ha : x * ((w : Int) * u) = (w : Int) * (T : Int) * (k2 * u) := by
    rw [hk2]
    calc
      (T : Int) * k2 * ((w : Int) * u)
        = (T : Int) * (k2 * ((w : Int) * u)) := Int.mul_assoc _ _ _
      _ = (T : Int) * ((w : Int) * (k2 * u)) := by
            congr 1; rw [← Int.mul_assoc, Int.mul_comm k2 w, Int.mul_assoc]
      _ = ((T : Int) * (w : Int)) * (k2 * u) := (Int.mul_assoc _ _ _).symm
      _ = ((w : Int) * (T : Int)) * (k2 * u) := by rw [Int.mul_comm (T : Int) (w : Int)]
  have hb : x * ((T : Int) * v) = (w : Int) * (T : Int) * (k1 * v) := by
    rw [hk1]
    calc
      (w : Int) * k1 * ((T : Int) * v)
        = (w : Int) * (k1 * ((T : Int) * v)) := Int.mul_assoc _ _ _
      _ = (w : Int) * ((T : Int) * (k1 * v)) := by
            congr 1; rw [← Int.mul_assoc, Int.mul_comm k1 T, Int.mul_assoc]
      _ = ((w : Int) * (T : Int)) * (k1 * v) := (Int.mul_assoc _ _ _).symm
  rw [← ha, ← hb, ← hx]

/-- Theorem 4 (CRT Amplification of Strict-Index `h`-Sum Covers). -/
theorem crt_amplification {h s : Nat} (w T : Nat) (hcop : Nat.Coprime w T)
    (W : Fin s → Int)
    (hW : ∀ z : Int, ∃ idx : Fin h → Fin s,
      (∀ a b : Fin h, a.val < b.val → (idx a).val < (idx b).val) ∧
      (w : Int) ∣ (finSum (fun a => W (idx a)) - z))
    (E : Fin s → Int → Prop)
    (hE : ∀ idx : Fin h → Fin s,
      (∀ a b : Fin h, a.val < b.val → (idx a).val < (idx b).val) →
      ∀ y : Int, ∃ e : Fin h → Int, (∀ a, E (idx a) (e a)) ∧ (T : Int) ∣ (finSum e - y))
    (z : Int) :
    ∃ (idx : Fin h → Fin s) (x : Fin h → Int),
      (∀ a b : Fin h, a.val < b.val → (idx a).val < (idx b).val) ∧
      (∀ a : Fin h, (w : Int) ∣ (x a - W (idx a)) ∧ ∃ e : Int, E (idx a) e ∧ (T : Int) ∣ (x a - e)) ∧
      ((w * T : Nat) : Int) ∣ (finSum x - z) := by
  obtain ⟨idx, hinc, hsumW⟩ := hW z
  obtain ⟨e, he_in, hsumE⟩ := hE idx hinc z
  have hlift : ∀ a : Fin h, ∃ xa : Int, (w : Int) ∣ (xa - W (idx a)) ∧ (T : Int) ∣ (xa - e a) :=
    fun a => crt_int_exists w T hcop (W (idx a)) (e a)
  let x : Fin h → Int := fun a => Classical.choose (hlift a)
  have hx : ∀ a : Fin h, (w : Int) ∣ (x a - W (idx a)) ∧ (T : Int) ∣ (x a - e a) :=
    fun a => Classical.choose_spec (hlift a)
  refine ⟨idx, x, hinc, fun a => ⟨(hx a).1, e a, he_in a, (hx a).2⟩, ?_⟩
  have hdvd_sum : ∀ {m : Nat} (d : Int) (f : Fin m → Int), (∀ a, d ∣ f a) → d ∣ finSum f := by
    intro m d f hf
    induction m with
    | zero => exact ⟨0, by simp [finSum]⟩
    | succ r ih =>
      simp only [finSum]
      obtain ⟨c1, hc1⟩ := ih (fun a => f a.castSucc) (fun a => hf a.castSucc)
      obtain ⟨c2, hc2⟩ := hf (Fin.last r)
      exact ⟨c1 + c2, by rw [hc1, hc2, Int.mul_add]⟩
  apply coprime_mul_dvd hcop
  · obtain ⟨c1, hc1⟩ := hdvd_sum (w : Int) (fun a => x a - W (idx a)) (fun a => (hx a).1)
    obtain ⟨c2, hc2⟩ := hsumW
    refine ⟨c1 + c2, ?_⟩
    rw [finSum_sub] at hc1
    rw [Int.mul_add, ← hc1, ← hc2]; omega
  · obtain ⟨c1, hc1⟩ := hdvd_sum (T : Int) (fun a => x a - e a) (fun a => (hx a).2)
    obtain ⟨c2, hc2⟩ := hsumE
    refine ⟨c1 + c2, ?_⟩
    rw [finSum_sub] at hc1
    rw [Int.mul_add, ← hc1, ← hc2]; omega

-- ============================================================================
-- PART V: Non-Negative Base-b Transfer Theorem (Postage Stamp Problem)
-- ============================================================================

def natFinSum {h : Nat} (f : Fin h → Nat) : Nat :=
  match h with
  | 0 => 0
  | m + 1 => natFinSum (fun i : Fin m => f i.castSucc) + f (Fin.last m)

theorem natFinSum_le_mul {h : Nat} (f : Fin h → Nat) (B : Nat) (hf : ∀ i, f i ≤ B) :
    natFinSum f ≤ h * B := by
  induction h with
  | zero => simp [natFinSum]
  | succ m ih =>
    simp only [natFinSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last m)
    rw [Nat.succ_mul]; omega

/-- Theorem 5 (Non-Negative Base-`b` Transfer Theorem for the Postage Stamp Problem). -/
theorem nonneg_base_b_transfer (h b N : Nat) (hh : h ≥ 2) (hb : b ≥ 1)
    (A_cyc : Nat → Prop)
    (hA_bound : ∀ x, A_cyc x → x < b)
    (hA_cover : ∀ a < b, ∃ α : Fin (h - 1) → Nat,
      (∀ i, A_cyc (α i)) ∧ natFinSum α % b = a)
    (D : Nat → Prop)
    (hD_cover : ∀ s ≤ (h - 2) * b, ∃ β : Fin h → Nat,
      (∀ i, D (β i)) ∧ natFinSum β = s)
    (s : Nat) (hs : s ≤ N) :
    ∃ γ : Fin h → Nat,
      (∀ i, A_cyc (γ i) ∨ (∃ c ≤ N / b, γ i = c * b) ∨ D (γ i)) ∧
      natFinSum γ = s := by
  by_cases hsmall : s ≤ (h - 2) * b
  · obtain ⟨β, hβ_in, hβ_sum⟩ := hD_cover s hsmall
    exact ⟨β, fun i => Or.inr (Or.inr (hβ_in i)), hβ_sum⟩
  · let a := s % b
    let c := s / b
    have ha : a < b := Nat.mod_lt s hb
    have hdiv : b * c + a = s := Nat.div_add_mod s b
    have hc_le : c ≤ N / b := Nat.div_le_div_right hs
    have hc_ge : c ≥ h - 2 := Classical.byContradiction fun hlt => by
      have hc1 : c + 1 ≤ h - 2 := by omega
      have hmul : b * (c + 1) ≤ b * (h - 2) := Nat.mul_le_mul_left b hc1
      rw [Nat.mul_succ] at hmul
      have : s < b * (c + 1) := by rw [Nat.mul_succ]; omega
      rw [Nat.mul_comm b (h - 2)] at hmul
      omega
    obtain ⟨α, hα_in, hα_mod⟩ := hA_cover a ha
    let Sα := natFinSum α
    let δ := Sα / b
    have hSα_eq : b * δ + a = Sα := by
      have := Nat.div_add_mod Sα b; rw [hα_mod] at this; exact this
    have hSα_le : Sα ≤ (h - 1) * (b - 1) :=
      natFinSum_le_mul α (b - 1) (fun i => Nat.le_sub_one_of_lt (hA_bound _ (hα_in i)))
    have hδ_le : δ ≤ h - 2 := Classical.byContradiction fun hgt => by
      have hδ1 : h - 1 ≤ δ := by omega
      have hmul : b * (h - 1) ≤ b * δ := Nat.mul_le_mul_left b hδ1
      have hsub : (h - 1) * (b - 1) + (h - 1) = (h - 1) * b := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb]
      rw [Nat.mul_comm b (h - 1)] at hmul
      omega
    have hcδ_le : c - δ ≤ N / b := Nat.le_trans (Nat.sub_le c δ) hc_le
    have hh_eq : (h - 1) + 1 = h := by omega
    let γ_aux : Fin ((h - 1) + 1) → Nat := fun i =>
      if hi : i.val < h - 1 then α ⟨i.val, hi⟩ else (c - δ) * b
    let γ : Fin h → Nat := fun i => γ_aux ⟨i.val, by omega⟩
    have hγ_sum : natFinSum γ = Sα + (c - δ) * b := by
      have haux : natFinSum γ_aux = natFinSum α + (c - δ) * b := by
        simp only [natFinSum]
        congr 1
        · have heq : (fun i : Fin (h - 1) => γ_aux i.castSucc) = α := by
            funext i; simp only [γ_aux, Fin.val_castSucc, i.isLt, ↓reduceDIte]
          rw [heq]
        · simp [γ_aux, Fin.last]
      have hcast : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f : Fin m1 → Nat),
          natFinSum (fun i : Fin m2 => f ⟨i.val, heq ▸ i.isLt⟩) = natFinSum f := by
        intro m1 m2 heq f; subst heq; rfl
      rw [← haux]
      exact hcast ((h - 1) + 1) h hh_eq γ_aux
    refine ⟨γ, ?_, ?_⟩
    · intro i
      dsimp only [γ, γ_aux]
      split
      · exact Or.inl (hα_in _)
      · exact Or.inr (Or.inl ⟨c - δ, hcδ_le, rfl⟩)
    · rw [hγ_sum]
      have h1 : (c - δ) * b + δ * b = c * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_trans hδ_le hc_ge)]
      rw [Nat.mul_comm b δ] at hSα_eq
      rw [Nat.mul_comm b c] at hdiv
      omega

theorem trivial_base_r_basis (h r : Nat) (hr : r ≥ 1) (s : Nat) (hs : s < r ^ h) :
    ∃ β : Fin h → Nat,
      (∀ i, ∃ d < r, β i = d * r ^ i.val) ∧
      natFinSum β = s := by
  induction h generalizing s with
  | zero =>
    simp at hs
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [natFinSum]; omega⟩
  | succ m ih =>
    let q := s / r ^ m
    let rem := s % r ^ m
    have hpow_pos : r ^ m ≥ 1 := Nat.one_le_pow m r hr
    have hrem_lt : rem < r ^ m := Nat.mod_lt s hpow_pos
    have hq_lt : q < r := by
      have : r ^ (m + 1) = r ^ m * r := Nat.pow_succ r m
      rw [this] at hs
      exact Nat.div_lt_of_lt_mul hs
    obtain ⟨β0, hβ0_in, hβ0_sum⟩ := ih rem hrem_lt
    let β : Fin (m + 1) → Nat := fun i =>
      if hi : i.val < m then β0 ⟨i.val, hi⟩ else q * r ^ m
    refine ⟨β, ?_, ?_⟩
    · intro i
      dsimp only [β]
      split
      · rename_i hi; exact hβ0_in ⟨i.val, hi⟩
      · rename_i hni
        have him : i.val = m := by have := i.isLt; omega
        rw [him]
        exact ⟨q, hq_lt, rfl⟩
    · simp only [natFinSum]
      have h1 : (fun i : Fin m => β i.castSucc) = β0 := by
        funext i; simp [β, Fin.castSucc, i.isLt]
      have h2 : β (Fin.last m) = q * r ^ m := by simp [β, Fin.last]
      rw [h1, h2, hβ0_sum]
      have hdm := Nat.div_add_mod s (r ^ m)
      rw [Nat.mul_comm (r ^ m) q] at hdm
      omega

-- ============================================================================
-- PART VI: Two-Stage Finite Seed Existence & Exact Integer Asymptotic Bounds
-- ============================================================================

/-- Natural-valued finite sum helpers. -/
theorem natFinSum_zero {n : Nat} : natFinSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [natFinSum, ih]

theorem natFinSum_add {n : Nat} (f g : Fin n → Nat) :
    natFinSum (fun i => f i + g i) = natFinSum f + natFinSum g := by
  induction n with
  | zero => rfl
  | succ m ih => simp [natFinSum, ih]; omega

theorem natFinSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    natFinSum (fun i => c * f i) = c * natFinSum f := by
  induction n with
  | zero => simp [natFinSum]
  | succ m ih => simp [natFinSum, ih, Nat.mul_add]

theorem natFinSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    natFinSum (fun i => f i * c) = natFinSum f * c := by
  induction n with
  | zero => simp [natFinSum]
  | succ m ih => simp [natFinSum, ih, Nat.add_mul]

theorem natFinSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natFinSum f = natFinSum g := by
  induction n with
  | zero => rfl
  | succ m ih => simp [natFinSum, h (Fin.last m), ih (fun i => h i.castSucc)]

theorem natFinSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    natFinSum (fun i => natFinSum (fun j => f i j)) =
    natFinSum (fun j => natFinSum (fun i => f i j)) := by
  induction m with
  | zero => simp [natFinSum, natFinSum_zero]
  | succ m ih =>
    simp only [natFinSum]
    rw [ih (fun i j => f i.castSucc j), ← natFinSum_add]

theorem natFinSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    natFinSum f ≤ natFinSum g := by
  induction n with
  | zero => simp [natFinSum]
  | succ m ih =>
    simp only [natFinSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

theorem natFinSum_const {n : Nat} (c : Nat) :
    natFinSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [natFinSum]
  | succ m ih => simp [natFinSum, ih, Nat.succ_mul]

/-- Pigeonhole (minimum): if `n >= 1`, there exists `i : Fin n` with `n * f i ≤ sum f`. -/
theorem natFinSum_exists_le {n : Nat} (hn : n ≥ 1) (f : Fin n → Nat) :
    ∃ i : Fin n, n * f i ≤ natFinSum f := by
  -- Proof by induction on n >= 1 via minimum element
  have hmin : ∀ m : Nat, m ≥ 1 → ∀ g : Fin m → Nat, ∃ i : Fin m, ∀ j : Fin m, g i ≤ g j := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      intro g
      cases r with
      | zero =>
        exact ⟨⟨0, Nat.zero_lt_one⟩, fun j => by have : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; exact Nat.le_refl _⟩
      | succ r' =>
        obtain ⟨i0, hi0⟩ := ih (Nat.succ_pos r') (fun k => g k.castSucc)
        by_cases hcmp : g i0.castSucc ≤ g (Fin.last (r' + 1))
        · refine ⟨i0.castSucc, fun j => ?_⟩
          by_cases hj : j = Fin.last (r' + 1)
          · rw [hj]; exact hcmp
          · have hlt : j.val < r' + 1 := by have := j.isLt; have hne : j.val ≠ r' + 1 := fun he => hj (Fin.ext he); omega
            exact hi0 ⟨j.val, hlt⟩
        · refine ⟨Fin.last (r' + 1), fun j => ?_⟩
          by_cases hj : j = Fin.last (r' + 1)
          · rw [hj]; exact Nat.le_refl _
          · have hlt : j.val < r' + 1 := by have := j.isLt; have hne : j.val ≠ r' + 1 := fun he => hj (Fin.ext he); omega
            have h1 := hi0 ⟨j.val, hlt⟩
            have hjeq : (⟨j.val, hlt⟩ : Fin (r' + 1)).castSucc = j := Fin.ext rfl
            rw [hjeq] at h1
            omega
  obtain ⟨i0, hi0⟩ := hmin n hn f
  refine ⟨i0, ?_⟩
  rw [← natFinSum_const (n := n) (f i0)]
  exact natFinSum_le hi0

/-- Pigeonhole (maximum): if `n >= 1`, there exists `i : Fin n` with `sum f ≤ n * f i`. -/
theorem natFinSum_exists_ge {n : Nat} (hn : n ≥ 1) (f : Fin n → Nat) :
    ∃ i : Fin n, natFinSum f ≤ n * f i := by
  have hmax : ∀ m : Nat, m ≥ 1 → ∀ g : Fin m → Nat, ∃ i : Fin m, ∀ j : Fin m, g j ≤ g i := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      intro g
      cases r with
      | zero =>
        exact ⟨⟨0, Nat.zero_lt_one⟩, fun j => by have : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; exact Nat.le_refl _⟩
      | succ r' =>
        obtain ⟨i0, hi0⟩ := ih (Nat.succ_pos r') (fun k => g k.castSucc)
        by_cases hcmp : g (Fin.last (r' + 1)) ≤ g i0.castSucc
        · refine ⟨i0.castSucc, fun j => ?_⟩
          by_cases hj : j = Fin.last (r' + 1)
          · rw [hj]; exact hcmp
          · have hlt : j.val < r' + 1 := by have := j.isLt; have hne : j.val ≠ r' + 1 := fun he => hj (Fin.ext he); omega
            exact hi0 ⟨j.val, hlt⟩
        · refine ⟨Fin.last (r' + 1), fun j => ?_⟩
          by_cases hj : j = Fin.last (r' + 1)
          · rw [hj]; exact Nat.le_refl _
          · have hlt : j.val < r' + 1 := by have := j.isLt; have hne : j.val ≠ r' + 1 := fun he => hj (Fin.ext he); omega
            have h1 := hi0 ⟨j.val, hlt⟩
            have hjeq : (⟨j.val, hlt⟩ : Fin (r' + 1)).castSucc = j := Fin.ext rfl
            rw [hjeq] at h1
            omega
  obtain ⟨i0, hi0⟩ := hmax n hn f
  refine ⟨i0, ?_⟩
  rw [← natFinSum_const (n := n) (f i0)]
  exact natFinSum_le hi0

/-- Exact finite Cauchy-Schwarz inequality over `Nat`:
    `(sum_i f i)^2 <= (count_{i : f i > 0}) * (sum_i (f i)^2)`. -/
theorem fin_cauchy_schwarz {n : Nat} (f : Fin n → Nat) :
    natFinSum f * natFinSum f ≤
      natFinSum (fun i => if f i > 0 then 1 else 0) * natFinSum (fun i => f i * f i) := by
  induction n with
  | zero => simp [natFinSum]
  | succ m ih =>
    let f' : Fin m → Nat := fun i => f i.castSucc
    let S := natFinSum f'
    let P := natFinSum (fun i => if f' i > 0 then 1 else 0)
    let Q := natFinSum (fun i => f' i * f' i)
    let a := f (Fin.last m)
    have hih : S * S ≤ P * Q := ih f'
    simp only [natFinSum]
    change (S + a) * (S + a) ≤ (P + if a > 0 then 1 else 0) * (Q + a * a)
    by_cases ha : a > 0
    · simp only [ha, ↓reduceIte]
      have hsq : ∀ x y : Nat, 2 * x * y ≤ x * x + y * y := by
        have hsq_le : ∀ x y : Nat, x ≤ y → 2 * x * y ≤ x * x + y * y := by
          intro x y hxy
          let d := y - x
          have hy : y = x + d := (Nat.add_sub_cancel' hxy).symm
          rw [hy]
          have hL : 2 * x * (x + d) = 2 * (x * x) + 2 * (x * d) := by
            rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
          have hR : x * x + (x + d) * (x + d) = 2 * (x * x) + 2 * (x * d) + d * d := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d x]
            omega
          omega
        intro x y
        by_cases hxy : x ≤ y
        · exact hsq_le x y hxy
        · have hyx : y ≤ x := by omega
          have h := hsq_le y x hyx
          rw [Nat.mul_assoc 2 y x, Nat.mul_comm y x, ← Nat.mul_assoc 2 x y, Nat.add_comm (y * y)] at h
          exact h
      have hcross : 2 * S * a ≤ Q + P * (a * a) := by
        dsimp only [S, Q, P]
        rw [← natFinSum_mul_left 2, ← natFinSum_mul_right _ a, ← natFinSum_mul_right _ (a * a), ← natFinSum_add]
        apply natFinSum_le; intro i
        by_cases hfi : f' i > 0
        · simp only [hfi, ↓reduceIte, Nat.one_mul]
          exact hsq (f' i) a
        · have hf0 : f' i = 0 := by omega
          simp [hf0]
      have hlhs : (S + a) * (S + a) = S * S + 2 * S * a + a * a := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm a S, Nat.mul_assoc 2 S a, Nat.two_mul]; omega
      have hrhs : (P + 1) * (Q + a * a) = P * Q + (Q + P * (a * a)) + a * a := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]; omega
      omega
    · have ha0 : a = 0 := by omega
      simp [ha0, hih]

/-- Theorem 6A0 (Stage 1 Second-Moment Existence Theorem):
    Over a finite sample space `Fin N` (`N >= 1`) and residue space `Fin w` (`w >= 1`),
    suppose a non-negative multiplicity table `X : Fin N → Fin w → Nat` satisfies, for every `z : Fin w`,
      `sum_ω X ω z = A` and `sum_ω (X ω z)^2 <= B` (with `B >= 1`),
    and suppose `(K + 1) * A * A >= K * N * B`.
    Then there exists a deterministic outcome `ω0 : Fin N` covering at least `K / (K + 1)` of `Fin w`:
      `(K + 1) * countBool (fun z => decide (X ω0 z > 0)) >= K * w`. -/
theorem stage1_second_moment_exists {N w : Nat} (hN : N ≥ 1)
    (X : Fin N → Fin w → Nat) (A B K : Nat) (hB : B ≥ 1)
    (h1 : ∀ z : Fin w, natFinSum (fun ω => X ω z) = A)
    (h2 : ∀ z : Fin w, natFinSum (fun ω => X ω z * X ω z) ≤ B)
    (hAB : (K + 1) * (A * A) ≥ K * N * B) :
    ∃ ω0 : Fin N, (K + 1) * natFinSum (fun z : Fin w => if X ω0 z > 0 then 1 else 0) ≥ K * w := by
  -- Step 1: For every target z, Cauchy-Schwarz gives (K + 1) * |{ω : X ω z > 0}| >= K * N
  have htarget : ∀ z : Fin w,
      (K + 1) * natFinSum (fun ω : Fin N => if X ω z > 0 then 1 else 0) ≥ K * N := by
    intro z
    have hcs := fin_cauchy_schwarz (fun ω : Fin N => X ω z)
    rw [h1 z] at hcs
    let Pz := natFinSum (fun ω : Fin N => if X ω z > 0 then 1 else 0)
    have hleB : A * A ≤ Pz * B := Nat.le_trans hcs (Nat.mul_le_mul_left Pz (h2 z))
    have hmul : K * N * B ≤ (K + 1) * Pz * B := by
      have h3 : (K + 1) * (A * A) ≤ (K + 1) * (Pz * B) := Nat.mul_le_mul_left (K + 1) hleB
      rw [← Nat.mul_assoc (K + 1) Pz B] at h3
      exact Nat.le_trans hAB h3
    exact Nat.le_of_mul_le_mul_right hmul hB
  -- Step 2: Sum over z : Fin w and swap sums!
  have hsum_z : natFinSum (fun _ : Fin w => K * N) ≤
      natFinSum (fun z : Fin w => (K + 1) * natFinSum (fun ω : Fin N => if X ω z > 0 then 1 else 0)) :=
    natFinSum_le htarget
  rw [natFinSum_const, natFinSum_mul_left, natFinSum_comm] at hsum_z
  -- Step 3: Pigeonhole (maximum) over ω : Fin N!
  obtain ⟨ω0, hω0⟩ := natFinSum_exists_ge hN
    (fun ω : Fin N => natFinSum (fun z : Fin w => if X ω z > 0 then 1 else 0))
  have hstep : w * (K * N) ≤ (K + 1) * (N * natFinSum (fun z : Fin w => if X ω0 z > 0 then 1 else 0)) :=
    Nat.le_trans hsum_z (Nat.mul_le_mul_left (K + 1) hω0)
  have hL : w * (K * N) = N * (K * w) := by
    rw [Nat.mul_comm K N, ← Nat.mul_assoc, Nat.mul_comm w N, Nat.mul_assoc, Nat.mul_comm w K]
  have hR : (K + 1) * (N * natFinSum (fun z : Fin w => if X ω0 z > 0 then 1 else 0)) =
      N * ((K + 1) * natFinSum (fun z : Fin w => if X ω0 z > 0 then 1 else 0)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (K + 1) N, Nat.mul_assoc]
  rw [hL, hR] at hstep
  exact ⟨ω0, Nat.le_of_mul_le_mul_left hstep hN⟩

/-- Algebraic verification of the Stage 1 moment condition for `w = M / K`:
    with `N = w^s1`, `A = M * w^(s1 - 1)`, `B = w^(s1 - 2) * M * (M + w)`,
    we have `(K + 1) * A^2 >= K * N * B` whenever `M >= K * w` (in particular for `w = M / K`). -/
theorem stage1_moment_algebra (s1 w K M : Nat) (hs1 : s1 ≥ 2) (hMK : M ≥ K * w) :
    let N := w ^ s1
    let A := M * w ^ (s1 - 1)
    let B := w ^ (s1 - 2) * M * (M + w)
    (K + 1) * (A * A) ≥ K * N * B := by
  intro N A B
  have hpow1 : w ^ (s1 - 1) * w ^ (s1 - 1) = w ^ (2 * s1 - 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : w ^ s1 * w ^ (s1 - 2) = w ^ (2 * s1 - 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hLHS : (K + 1) * (A * A) = ((K + 1) * M) * (M * w ^ (2 * s1 - 2)) := by
    dsimp only [A]
    calc
      (K + 1) * (M * w ^ (s1 - 1) * (M * w ^ (s1 - 1)))
        = (K + 1) * (M * (M * (w ^ (s1 - 1) * w ^ (s1 - 1)))) := by
            congr 1
            rw [Nat.mul_assoc M, ← Nat.mul_assoc (w ^ (s1 - 1)), Nat.mul_comm (w ^ (s1 - 1)) M, Nat.mul_assoc M]
      _ = (K + 1) * (M * (M * w ^ (2 * s1 - 2))) := by rw [hpow1]
      _ = ((K + 1) * M) * (M * w ^ (2 * s1 - 2)) := by rw [Nat.mul_assoc]
  have hRHS : K * N * B = (K * (M + w)) * (M * w ^ (2 * s1 - 2)) := by
    dsimp only [N, B]
    calc
      K * w ^ s1 * (w ^ (s1 - 2) * M * (M + w))
        = K * ((w ^ s1 * w ^ (s1 - 2)) * M * (M + w)) := by
            rw [Nat.mul_assoc K, Nat.mul_assoc (w ^ s1), Nat.mul_assoc (w ^ s1)]
      _ = K * (w ^ (2 * s1 - 2) * M * (M + w)) := by rw [hpow2]
      _ = K * ((M + w) * (M * w ^ (2 * s1 - 2))) := by
            congr 1; rw [Nat.mul_comm (w ^ (2 * s1 - 2)) M, Nat.mul_comm (M * w ^ (2 * s1 - 2)) (M + w)]
      _ = (K * (M + w)) * (M * w ^ (2 * s1 - 2)) := by rw [Nat.mul_assoc]
  rw [hLHS, hRHS]
  have hcore : K * (M + w) ≤ (K + 1) * M := by
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm (K * M) M]
    have : K * w + K * M ≤ M + K * M := Nat.add_le_add_right hMK (K * M)
    omega
  exact Nat.mul_le_mul_right _ hcore

/-- Boolean set cardinality over `Fin w`. -/
def countBool {w : Nat} (P : Fin w → Bool) : Nat :=
  natFinSum (fun x : Fin w => if P x then 1 else 0)

theorem countBool_le {w : Nat} (P : Fin w → Bool) : countBool P ≤ w := by
  dsimp only [countBool]
  have h := natFinSum_le (n := w) (f := fun x => if P x then 1 else 0) (g := fun _ => 1)
    (fun x => by cases P x <;> simp)
  rw [natFinSum_const, Nat.mul_one] at h
  exact h

/-- Shift-invariance of finite sum over `Fin w`: summing `f ((z + w - c) % w)` over `c : Fin w`
    equals `natFinSum f`. -/
theorem natFinSum_shift_sub {w : Nat} (hw : w ≥ 1) (f : Fin w → Nat) (z : Fin w) :
    natFinSum (fun c : Fin w => f ⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩) = natFinSum f := by
  -- Split c into c <= z (maps bijectively to 0..z in reverse) and c > z (maps bijectively to z+1..w-1 in reverse)
  -- Cleanest proof: prove for any bijection g : Fin w → Fin w with inverse gInv!
  have hbij : ∀ (g gInv : Fin w → Fin w),
      (∀ x, gInv (g x) = x) → (∀ y, g (gInv y) = y) →
      natFinSum (fun x => f (g x)) = natFinSum f := by
    intro g gInv hL hR
    -- Double-sum trick: sum_x f(g x) = sum_x sum_y (if g x = y then f y else 0) = sum_y f y!
    have hsingle : ∀ {n : Nat} (k : Fin n) (v : Nat), natFinSum (fun i : Fin n => if i = k then v else 0) = v := by
      intro n
      induction n with
      | zero => intro k; exact Fin.elim0 k
      | succ m ih =>
        intro k v
        simp only [natFinSum]
        by_cases hk : k = Fin.last m
        · subst hk
          have h0 : natFinSum (fun i : Fin m => if i.castSucc = Fin.last m then v else 0) = 0 := by
            rw [natFinSum_congr (g := fun _ => 0)]
            · exact natFinSum_zero
            · intro i; have hne : i.castSucc ≠ Fin.last m := by intro h; have := congrArg Fin.val h; simp at this; omega
              simp [hne]
          rw [h0]; simp
        · have hlt : k.val < m := by have := k.isLt; have hne : k.val ≠ m := fun he => hk (Fin.ext he); omega
          let k' : Fin m := ⟨k.val, hlt⟩
          have h1 : natFinSum (fun i : Fin m => if i.castSucc = k then v else 0) = v := by
            rw [natFinSum_congr (g := fun i : Fin m => if i = k' then v else 0)]
            · exact ih k' v
            · intro i; apply ite_iff; constructor
              · intro h; exact Fin.ext (by simpa [Fin.castSucc, k'] using congrArg Fin.val h)
              · intro h; exact Fin.ext (by simpa [Fin.castSucc, k'] using congrArg Fin.val h)
          have hne_last : Fin.last m ≠ k := Ne.symm hk
          rw [h1]; simp [hne_last]
    calc
      natFinSum (fun x : Fin w => f (g x))
        = natFinSum (fun x : Fin w => natFinSum (fun y : Fin w => if y = g x then f y else 0)) := by
            apply natFinSum_congr; intro x
            rw [← hsingle (g x) (f (g x))]
            apply natFinSum_congr; intro y
            by_cases hy : y = g x
            · subst hy; simp
            · simp [hy]
      _ = natFinSum (fun y : Fin w => natFinSum (fun x : Fin w => if y = g x then f y else 0)) :=
            natFinSum_comm _
      _ = natFinSum (fun y : Fin w => natFinSum (fun x : Fin w => if x = gInv y then f y else 0)) := by
            apply natFinSum_congr; intro y; apply natFinSum_congr; intro x
            apply ite_iff; constructor
            · intro hy; rw [hy, hL x]
            · intro hx; rw [hx, hR y]
      _ = natFinSum f := by
            apply natFinSum_congr; intro y; exact hsingle (gInv y) (f y)
  let g : Fin w → Fin w := fun c => ⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩
  apply hbij g g
  · intro x
    apply Fin.ext
    dsimp only [g]
    have hx := x.isLt; have hz := z.isLt
    by_cases hxz : x.val ≤ z.val
    · have h1 : (z.val + w - x.val) % w = z.val - x.val := by
        have : z.val + w - x.val = (z.val - x.val) + w := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : z.val + w - (z.val - x.val) = x.val + w := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have h1 : (z.val + w - x.val) % w = z.val + w - x.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : z.val + w - (z.val + w - x.val) = x.val := by omega
      rw [h2, Nat.mod_eq_of_lt hx]
  · intro y
    apply Fin.ext
    dsimp only [g]
    have hy := y.isLt; have hz := z.isLt
    by_cases hyz : y.val ≤ z.val
    · have h1 : (z.val + w - y.val) % w = z.val - y.val := by
        have : z.val + w - y.val = (z.val - y.val) + w := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : z.val + w - (z.val - y.val) = y.val + w := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · have h1 : (z.val + w - y.val) % w = z.val + w - y.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : z.val + w - (z.val + w - y.val) = y.val := by omega
      rw [h2, Nat.mod_eq_of_lt hy]

/-- Theorem 6A (Stage 2 Greedy Covering Theorem):
    Let `w >= 1`, `K >= 1`, `S1 : Fin w → Bool` with `(K + 1) * countBool S1 >= K * w`.
    For any `s2` with `(K + 1) ^ s2 > w`, there exists a list `W2 : List (Fin w)` of length `s2`
    such that every `z : Fin w` is covered by `S1 + W2` modulo `w`. -/
theorem greedy_covering_exists (w K s2 : Nat) (hw : w ≥ 1)
    (S1 : Fin w → Bool) (hS1 : (K + 1) * countBool S1 ≥ K * w)
    (hs2 : (K + 1) ^ s2 > w) :
    ∃ W2 : List (Fin w), W2.length = s2 ∧
      ∀ z : Fin w, ∃ x : Fin w, S1 x = true ∧ ∃ c ∈ W2, (x.val + c.val) % w = z.val := by
  -- Single greedy step lemma: given any U : Fin w → Bool, there exists c : Fin w shrinking U by (K+1)
  have hstep : ∀ U : Fin w → Bool, ∃ c : Fin w,
      (K + 1) * countBool (fun z : Fin w => U z && !(S1 ⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩)) ≤ countBool U := by
    intro U
    let f : Fin w → Nat := fun c =>
      countBool (fun z : Fin w => U z && !(S1 ⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩))
    obtain ⟨c0, hc0⟩ := natFinSum_exists_le hw f
    -- Evaluate natFinSum f = countBool U * (w - countBool S1)!
    have hsum_f : natFinSum f = countBool U * (w - countBool S1) := by
      dsimp only [f, countBool]
      rw [natFinSum_comm]
      have hinner : ∀ z : Fin w,
          natFinSum (fun c : Fin w => if (U z && !(S1 ⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩)) then 1 else 0) =
          (if U z then 1 else 0) * (w - countBool S1) := by
        intro z
        cases hUz : U z with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
          exact natFinSum_zero
        | true =>
          simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
          have hsh := natFinSum_shift_sub hw (fun x : Fin w => if !(S1 x) then 1 else 0) z
          rw [hsh]
          -- sum_x (if !S1 x then 1 else 0) + countBool S1 = w
          have hcomp : natFinSum (fun x : Fin w => if !(S1 x) then 1 else 0) + countBool S1 = w := by
            dsimp only [countBool]
            rw [← natFinSum_add]
            rw [natFinSum_congr (g := fun _ => 1)]
            · rw [natFinSum_const, Nat.mul_one]
            · intro x; cases S1 x <;> simp
          omega
      rw [natFinSum_congr hinner, natFinSum_mul_right]
      rfl
    rw [hsum_f] at hc0
    -- Multiply hc0 by (K + 1) and use (K + 1) * (w - countBool S1) <= w!
    have hcompl_bound : (K + 1) * (w - countBool S1) ≤ w := by
      have hle : countBool S1 ≤ w := countBool_le S1
      have h1 : (K + 1) * (w - countBool S1) + (K + 1) * countBool S1 = (K + 1) * w := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h2 : (K + 1) * w = K * w + w := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmul1 : (K + 1) * (w * f c0) ≤ (K + 1) * (countBool U * (w - countBool S1)) :=
      Nat.mul_le_mul_left (K + 1) hc0
    have hmul2 : (K + 1) * (countBool U * (w - countBool S1)) ≤ countBool U * w := by
      have hre : (K + 1) * (countBool U * (w - countBool S1)) = countBool U * ((K + 1) * (w - countBool S1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (K + 1) (countBool U), Nat.mul_assoc]
      rw [hre]
      exact Nat.mul_le_mul_left (countBool U) hcompl_bound
    have hmul3 : w * ((K + 1) * f c0) ≤ w * countBool U := by
      have hl : w * ((K + 1) * f c0) = (K + 1) * (w * f c0) := by
        rw [← Nat.mul_assoc, Nat.mul_comm w (K + 1), Nat.mul_assoc]
      have hr : w * countBool U = countBool U * w := Nat.mul_comm _ _
      rw [hl, hr]
      exact Nat.le_trans hmul1 hmul2
    exact ⟨c0, Nat.le_of_mul_le_mul_left hmul3 hw⟩
  -- Build W2 inductively of length m with remaining uncovered set U satisfying (K+1)^m * countBool U <= w
  have hbuild : ∀ m : Nat, ∃ (W2 : List (Fin w)) (U : Fin w → Bool),
      W2.length = m ∧
      (K + 1) ^ m * countBool U ≤ w ∧
      (∀ z : Fin w, U z = false → ∃ x : Fin w, S1 x = true ∧ ∃ c ∈ W2, (x.val + c.val) % w = z.val) := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], fun _ => true, rfl, ?_, fun z hz => by simp at hz⟩
      simp only [Nat.pow_zero, Nat.one_mul, countBool, ↓reduceIte, natFinSum_const, Nat.mul_one]
      exact Nat.le_refl w
    | succ r ih =>
      obtain ⟨W2, U, hlen, hcnt, hcov⟩ := ih
      obtain ⟨c, hc⟩ := hstep U
      let U' : Fin w → Bool := fun z => U z && !(S1 ⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩)
      refine ⟨c :: W2, U', by simp [hlen], ?_, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left ((K + 1) ^ r) hc) hcnt
      · intro z hz
        cases hUz : U z with
        | false =>
          obtain ⟨x, hx, c', hc', heq⟩ := hcov z hUz
          exact ⟨x, hx, c', List.mem_cons_of_mem c hc', heq⟩
        | true =>
          dsimp only [U'] at hz
          rw [hUz, Bool.true_and] at hz
          have hS1_true : S1 ⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩ = true := by
            cases hval : S1 ⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩ with
            | false => rw [hval] at hz; simp at hz
            | true => rfl
          refine ⟨⟨(z.val + w - c.val) % w, Nat.mod_lt _ hw⟩, hS1_true, c, List.mem_cons_self, ?_⟩
          have hc_lt := c.isLt; have hz_lt := z.isLt
          have hadd : ((z.val + w - c.val) % w + c.val) % w = (z.val + w - c.val + c.val) % w := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hadd]
          have hcancel : z.val + w - c.val + c.val = z.val + w := by omega
          rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hz_lt]
  obtain ⟨W2, U, hlen, hcnt, hcov⟩ := hbuild s2
  have hU0 : countBool U = 0 := Classical.byContradiction fun hne => by
    have hge1 : countBool U ≥ 1 := by omega
    have h1 : (K + 1) ^ s2 * 1 ≤ (K + 1) ^ s2 * countBool U := Nat.mul_le_mul_left _ hge1
    rw [Nat.mul_one] at h1
    omega
  refine ⟨W2, hlen, fun z => hcov z ?_⟩
  cases hUz : U z with
  | false => rfl
  | true =>
    exfalso
    have hge1 : 1 ≤ countBool U := by
      dsimp only [countBool]
      have hsingle : ∀ {n : Nat} (k : Fin n), natFinSum (fun x : Fin n => if x = k then 1 else 0) = 1 := by
        intro n
        induction n with
        | zero => intro k; exact Fin.elim0 k
        | succ m ih =>
          intro k
          simp only [natFinSum]
          by_cases hk : k = Fin.last m
          · subst hk
            have h0 : natFinSum (fun i : Fin m => if i.castSucc = Fin.last m then 1 else 0) = 0 := by
              rw [natFinSum_congr (g := fun _ => 0)]
              · exact natFinSum_zero
              · intro i; have hne : i.castSucc ≠ Fin.last m := by intro h; have := congrArg Fin.val h; simp at this; omega
                simp [hne]
            rw [h0]; simp
          · have hlt : k.val < m := by have := k.isLt; have hne : k.val ≠ m := fun he => hk (Fin.ext he); omega
            let k' : Fin m := ⟨k.val, hlt⟩
            have h1 : natFinSum (fun i : Fin m => if i.castSucc = k then 1 else 0) = 1 := by
              rw [natFinSum_congr (g := fun i : Fin m => if i = k' then 1 else 0)]
              · exact ih k'
              · intro i; apply ite_iff; constructor
                · intro h; exact Fin.ext (by simpa [Fin.castSucc, k'] using congrArg Fin.val h)
                · intro h; exact Fin.ext (by simpa [Fin.castSucc, k'] using congrArg Fin.val h)
            have hne_last : Fin.last m ≠ k := Ne.symm hk
            rw [h1]; simp [hne_last]
      refine Nat.le_trans (Nat.le_of_eq (hsingle z).symm) ?_
      apply natFinSum_le; intro x
      by_cases hx : x = z
      · subst hx; simp [hUz]
      · simp [hx]
    omega

/-- Pure-`Nat` factorial and falling factorial and binomial coefficient. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => falling n k * (n - k)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem fact_pos (n : Nat) : fact n ≥ 1 := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ m ih => simp only [fact]; exact Nat.mul_pos (Nat.succ_pos m) ih

theorem falling_succ_left (n k : Nat) (hk : k ≤ n) :
    falling (n + 1) (k + 1) = (n + 1) * falling n k := by
  induction k with
  | zero => simp [falling]
  | succ m ih =>
    change falling (n + 1) (m + 1) * (n + 1 - (m + 1)) = (n + 1) * (falling n m * (n - m))
    rw [ih (Nat.le_of_succ_le hk), Nat.mul_assoc, Nat.succ_sub_succ]

theorem choose_mul_fact (n k : Nat) : choose n k * fact k = falling n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [choose, fact, falling]
    | succ m => simp [choose, falling]
  | succ n' ih =>
    cases k with
    | zero => simp [choose, fact, falling]
    | succ k' =>
      by_cases hk : k' ≤ n'
      · simp only [choose, Nat.add_mul]
        have h1 : choose n' k' * fact (k' + 1) = (k' + 1) * falling n' k' := by
          rw [fact, ← Nat.mul_assoc, Nat.mul_comm (choose n' k') (k' + 1), Nat.mul_assoc, ih k']
        have h2 : choose n' (k' + 1) * fact (k' + 1) = falling n' (k' + 1) := ih (k' + 1)
        rw [h1, h2, falling, falling_succ_left n' k' hk]
        have hsum : (k' + 1) + (n' - k') = n' + 1 := by omega
        rw [Nat.mul_comm (falling n' k') (n' - k'), ← Nat.add_mul, hsum]
      · -- k' > n': both sides are 0!
        have hc0 : ∀ a b : Nat, b > a → choose a b = 0 := by
          intro a; induction a with
          | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
          | succ a' iha => intro b hb; cases b with | zero => omega | succ b' =>
            simp only [choose, iha b' (by omega), iha (b' + 1) (by omega)]
        have hf0 : ∀ a b : Nat, b > a → falling a b = 0 := by
          intro a b hb
          induction b with
          | zero => omega
          | succ b' ihb =>
            by_cases heq : b' = a
            · subst heq; simp [falling]
            · simp [falling, ihb (by omega)]
        rw [hc0 (n' + 1) (k' + 1) (by omega), hf0 (n' + 1) (k' + 1) (by omega)]
        simp

/-- Pure-`Nat` Bernoulli product lower bound:
    `2 * falling N k + k * (k - 1) * N^(k - 1) >= 2 * N^k` for all `k <= N`. -/
theorem falling_bernoulli_lower (N : Nat) : ∀ k : Nat, k ≤ N →
    2 * falling N k + k * (k - 1) * N ^ (k - 1) ≥ 2 * N ^ k := by
  intro k hk
  induction k with
  | zero => simp [falling]
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hk
    have hih := ih hm
    cases m with
    | zero => simp [falling]
    | succ m' =>
      -- Multiply hih by (N - (m' + 1))!
      have hmul := Nat.mul_le_mul_right (N - (m' + 1)) hih
      rw [Nat.add_mul] at hmul
      -- Left term: 2 * falling N (m' + 1) * (N - (m' + 1)) = 2 * falling N (m' + 2)
      have hL1 : 2 * falling N (m' + 1) * (N - (m' + 1)) = 2 * falling N (m' + 2) := by
        change 2 * falling N (m' + 1) * (N - (m' + 1)) = 2 * (falling N (m' + 1) * (N - (m' + 1)))
        rw [Nat.mul_assoc]
      -- Middle term: (m'+1)*m' * N^m' * (N - (m'+1)) <= (m'+1)*m' * N^(m'+1)
      have hL2 : (m' + 1) * m' * N ^ m' * (N - (m' + 1)) ≤ (m' + 1) * m' * N ^ (m' + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc ((m' + 1) * m')]
        exact Nat.mul_le_mul_left _ (Nat.sub_le N (m' + 1))
      -- Right term: 2 * N^(m'+1) * (N - (m'+1)) + 2 * (m'+1) * N^(m'+1) = 2 * N^(m'+2)
      have hR : 2 * N ^ (m' + 1) * (N - (m' + 1)) + 2 * (m' + 1) * N ^ (m' + 1) = 2 * N ^ (m' + 2) := by
        have h1 : 2 * (m' + 1) * N ^ (m' + 1) = 2 * N ^ (m' + 1) * (m' + 1) := by
          rw [Nat.mul_assoc 2, Nat.mul_comm (m' + 1), ← Nat.mul_assoc 2]
        rw [h1, ← Nat.mul_add, Nat.sub_add_cancel hm, Nat.mul_assoc, ← Nat.pow_succ]
      -- Combine (m'+1)*m' + 2*(m'+1) = (m'+2)*(m'+1)
      have hcoef : (m' + 1) * m' + 2 * (m' + 1) = (m' + 2) * (m' + 1) := by
        rw [Nat.mul_comm (m' + 1) m', ← Nat.add_mul, Nat.add_comm]
      have hcomb : (m' + 1) * m' * N ^ (m' + 1) + 2 * (m' + 1) * N ^ (m' + 1) =
          (m' + 2) * (m' + 1) * N ^ (m' + 1) := by
        rw [← Nat.add_mul, hcoef]
      simp only [Nat.add_sub_cancel] at hih hmul ⊢
      change 2 * falling N (m' + 2) + (m' + 2) * (m' + 1) * N ^ (m' + 1) ≥ 2 * N ^ (m' + 2)
      omega

theorem fact_le_pow (h : Nat) (hh : h ≥ 3) : fact (h - 1) ≤ h ^ (2 * h - 4) := by
  have haux : ∀ k : Nat, k ≤ h → fact k ≤ h ^ k := by
    intro k hk
    induction k with
    | zero => simp [fact]
    | succ m ih =>
      simp only [fact, Nat.pow_succ]
      rw [Nat.mul_comm (h ^ m) h]
      exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))
  -- Better: fact (h - 1) <= h^(h - 1) and for h >= 3, h - 1 <= 2*h - 4? Wait: at h=3, h-1=2 = 2*h-4!
  -- Check: for h >= 3, h - 1 <= 2*h - 4  <=>  3 <= h! TRUE!!
  have h1 : fact (h - 1) ≤ h ^ (h - 1) := haux (h - 1) (by omega)
  have h2 : h ^ (h - 1) ≤ h ^ (2 * h - 4) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_trans h1 h2

theorem falling_le_pow (N k : Nat) : falling N k ≤ N ^ k := by
  induction k with
  | zero => simp [falling]
  | succ m ih =>
    simp only [falling, Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le N m)

/-- Theorem 6B (Exact Pure-Integer Asymptotic Seed Bounds):
    For every `h >= 3`, setting `w = choose (h^2) (h - 1) / h`, we have:
      (1) `2 * w * h! >= h^(2h - 2)`   (so `w^(1/h) >= h^2 / (2 h^2 h!)^(1/h)`),
      (2) `w < (h + 1)^(2h - 3)`       (so Stage 2 needs at most `s2 = 2h - 3` elements). -/
theorem asymptotic_w_lower (h : Nat) (hh : h ≥ 3) :
    2 * (choose (h * h) (h - 1) / h) * fact h ≥ h ^ (2 * h - 2) := by
  let w := choose (h * h) (h - 1) / h
  have hkh : h - 1 ≤ h * h := by
    have : h ≤ h * h := Nat.le_mul_self h; omega
  have hbern := falling_bernoulli_lower (h * h) (h - 1) hkh
  -- Rewrite (h*h)^k = h^(2*k)
  have hpow_sq : ∀ k : Nat, (h * h) ^ k = h ^ (2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  rw [hpow_sq (h - 1), hpow_sq (h - 1 - 1)] at hbern
  have he1 : 2 * (h - 1) = 2 * h - 2 := by omega
  have he2 : 2 * (h - 1 - 1) = 2 * h - 4 := by omega
  rw [he1, he2] at hbern
  -- Rewrite 2 * h^(2h-2) = 2 * h^2 * h^(2h-4)
  have hsplit_pow : h ^ (2 * h - 2) = h * h * h ^ (2 * h - 4) := by
    have : 2 * h - 2 = (2 * h - 4) + 2 := by omega
    rw [this, Nat.pow_add, Nat.pow_two, Nat.mul_comm]
  -- (h - 1)*(h - 2) + (3*h - 2) = h*h
  have hquad : (h - 1) * (h - 1 - 1) + (3 * h - 2) = h * h := by
    have h1 : (h - 1) * (h - 2) + (h - 1) * 2 = (h - 1) * h := by
      rw [← Nat.mul_add]; congr 1; omega
    have h2 : (h - 1) * h + h = h * h := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have h3 : h - 1 - 1 = h - 2 := by omega
    rw [h3]; omega
  -- So 2 * falling (h*h) (h-1) >= h^(2h-2) + (3*h - 2) * h^(2h-4)
  have hfall : 2 * falling (h * h) (h - 1) ≥ h ^ (2 * h - 2) + (3 * h - 2) * h ^ (2 * h - 4) := by
    have htmp : (h - 1) * (h - 1 - 1) * h ^ (2 * h - 4) + (3 * h - 2) * h ^ (2 * h - 4) =
        h ^ (2 * h - 2) := by
      rw [← Nat.add_mul, hquad, ← hsplit_pow]
    omega
  -- Now relate falling to w via choose_mul_fact and div_add_mod:
  -- choose (h*h) (h-1) <= h * w + (h - 1)
  have hdiv : choose (h * h) (h - 1) = h * w + choose (h * h) (h - 1) % h :=
    (Nat.div_add_mod (choose (h * h) (h - 1)) h).symm
  have hmod : choose (h * h) (h - 1) % h ≤ h - 1 :=
    Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
  have hchoose_le : choose (h * h) (h - 1) ≤ h * w + (h - 1) := by omega
  have hfact_h : h * fact (h - 1) = fact h := by
    cases h with
    | zero => omega
    | succ h' => rfl
  have hfall_le : 2 * falling (h * h) (h - 1) ≤ 2 * w * fact h + 2 * (h - 1) * fact (h - 1) := by
    rw [← choose_mul_fact]
    have h1 : 2 * (choose (h * h) (h - 1) * fact (h - 1)) ≤ 2 * ((h * w + (h - 1)) * fact (h - 1)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (fact (h - 1)) hchoose_le)
    rw [Nat.add_mul, Nat.mul_add] at h1
    have h2 : 2 * (h * w * fact (h - 1)) = 2 * w * fact h := by
      rw [← hfact_h]
      calc
        2 * (h * w * fact (h - 1)) = 2 * (w * h * fact (h - 1)) := by rw [Nat.mul_comm h w]
        _ = 2 * (w * (h * fact (h - 1))) := by rw [Nat.mul_assoc w h]
        _ = 2 * w * (h * fact (h - 1)) := (Nat.mul_assoc 2 w _).symm
    have h3 : 2 * ((h - 1) * fact (h - 1)) = 2 * (h - 1) * fact (h - 1) := (Nat.mul_assoc 2 (h - 1) _).symm
    rw [h2, h3] at h1
    exact h1
  -- Finally, 2*(h-1)*fact(h-1) <= (3*h - 2) * h^(2h-4)
  have herr : 2 * (h - 1) * fact (h - 1) ≤ (3 * h - 2) * h ^ (2 * h - 4) :=
    Nat.mul_le_mul (by omega) (fact_le_pow h hh)
  dsimp only [w] at hfall_le
  omega

theorem asymptotic_w_upper (h : Nat) (hh : h ≥ 3) :
    choose (h * h) (h - 1) / h < (h + 1) ^ (2 * h - 3) := by
  have h1 : choose (h * h) (h - 1) ≤ falling (h * h) (h - 1) := by
    rw [← choose_mul_fact]
    exact Nat.le_mul_of_pos_right _ (fact_pos (h - 1))
  have h2 : falling (h * h) (h - 1) ≤ (h * h) ^ (h - 1) := falling_le_pow (h * h) (h - 1)
  have hpow_sq : ∀ k : Nat, (h * h) ^ k = h ^ (2 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  rw [hpow_sq (h - 1)] at h2
  have h3 : choose (h * h) (h - 1) ≤ h ^ (2 * h - 3) * h := by
    have hexp : 2 * (h - 1) = (2 * h - 3) + 1 := by omega
    rw [hexp, Nat.pow_succ] at h2
    exact Nat.le_trans h1 h2
  have h4 : choose (h * h) (h - 1) / h ≤ h ^ (2 * h - 3) := by
    have hdiv := Nat.div_le_div_right (c := h) h3
    rw [Nat.mul_div_cancel _ (by omega)] at hdiv
    exact hdiv
  have h5 : h ^ (2 * h - 3) < (h + 1) ^ (2 * h - 3) := by
    have hexp_pos : 2 * h - 3 ≥ 1 := by omega
    clear h1 h2 h3 h4 hpow_sq
    generalize 2 * h - 3 = e at hexp_pos
    induction e with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have hprev := ih (Nat.succ_pos m')
        have hmul1 : h ^ (m' + 1) * h < (h + 1) ^ (m' + 1) * h :=
          Nat.mul_lt_mul_of_pos_right hprev (by omega)
        have hmul2 : (h + 1) ^ (m' + 1) * h ≤ (h + 1) ^ (m' + 1) * (h + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ h)
        exact Nat.lt_of_lt_of_le hmul1 hmul2
  exact Nat.lt_of_le_of_lt h4 h5

-- ============================================================================
-- PART VII: Certified Explicit Record Seeds for h = 2, 3, 4, 5
-- ============================================================================

/-- Check whether residue `r` is reachable as a sum of `k` elements from `L` (strictly increasing indices) mod `w`. -/
def canReach (w : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, target => target % w == 0
  | _ + 1, [], _ => false
  | k + 1, x :: xs, target =>
      canReach w k xs ((target + w - x % w) % w) || canReach w (k + 1) xs target

/-- Divide-and-conquer range checker of recursion depth `d` over `[lo, hi)`. -/
def allRangeTree (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, hi => if lo < hi then p lo else true
  | d + 1, lo, hi =>
      if hi ≤ lo then true
      else
        let mid := lo + (hi - lo) / 2
        allRangeTree p d lo mid && allRangeTree p d mid hi

theorem allRangeTree_sound (p : Nat → Bool) : ∀ (d lo hi : Nat),
    hi - lo ≤ 2 ^ d → allRangeTree p d lo hi = true →
    ∀ r : Nat, lo ≤ r → r < hi → p r = true := by
  intro d
  induction d with
  | zero =>
    intro lo hi hlen h r hlo hhi
    simp only [Nat.pow_zero] at hlen
    have hreq : r = lo := by omega
    subst hreq
    simp only [allRangeTree, hhi, ↓reduceIte] at h
    exact h
  | succ d' ih =>
    intro lo hi hlen h r hlo hhi
    simp only [allRangeTree] at h
    have hnot : ¬ (hi ≤ lo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at h
    let mid := lo + (hi - lo) / 2
    by_cases hrmid : r < mid
    · exact ih lo mid (by rw [Nat.pow_succ] at hlen; omega) h.1 r hlo hrmid
    · exact ih mid hi (by rw [Nat.pow_succ] at hlen; omega) h.2 r (by omega) hhi

/-- Check whether every residue `0, 1, ..., w - 1` is reachable using depth `d` (`w <= 2^d`). -/
def isStrictSumCover (d h w : Nat) (W : List Nat) : Bool :=
  allRangeTree (fun r => canReach w h W r) d 0 w

/-- Soundness of `canReach`: if `canReach w k W r = true`, then there exists a strictly
    increasing `k`-tuple of indices into `W` whose sum is congruent to `r` mod `w`. -/
theorem canReach_sound (w : Nat) (hw : w ≥ 1) : ∀ (k : Nat) (W : List Nat) (target : Nat),
    canReach w k W target = true →
    ∃ idx : Fin k → Fin W.length,
      (∀ a b : Fin k, a.val < b.val → (idx a).val < (idx b).val) ∧
      natFinSum (fun a => W.get (idx a)) % w = target % w := by
  intro k
  induction k with
  | zero =>
    intro W target h
    simp only [canReach, beq_iff_eq] at h
    refine ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_⟩
    simp only [natFinSum, Nat.zero_mod]
    exact h.symm
  | succ k' ih =>
    intro W
    induction W with
    | nil => intro target h; simp [canReach] at h
    | cons x xs ihW =>
      intro target h
      simp only [canReach, Bool.or_eq_true] at h
      cases h with
      | inl htake =>
        obtain ⟨idx', hinc', hsum'⟩ := ih xs ((target + w - x % w) % w) htake
        let idx : Fin (k' + 1) → Fin (x :: xs).length := fun a =>
          match a with
          | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
          | ⟨a' + 1, ha⟩ => ⟨(idx' ⟨a', Nat.lt_of_succ_lt_succ ha⟩).val + 1, Nat.succ_lt_succ (idx' _).isLt⟩
        refine ⟨idx, ?_, ?_⟩
        · intro a b hab
          cases a with | mk av ha =>
          cases b with | mk bv hb =>
          cases av with
          | zero =>
            cases bv with
            | zero => simp at hab
            | succ bv' => simp [idx]
          | succ av' =>
            cases bv with
            | zero => simp at hab
            | succ bv' =>
              simp only [idx]
              exact Nat.succ_lt_succ (hinc' ⟨av', Nat.lt_of_succ_lt_succ ha⟩ ⟨bv', Nat.lt_of_succ_lt_succ hb⟩ (by simp at hab; omega))
        · -- Sum of idx equals x + natFinSum (fun a => xs.get (idx' a))
          have hsum_eq : natFinSum (fun a : Fin (k' + 1) => (x :: xs).get (idx a)) =
              x + natFinSum (fun a : Fin k' => xs.get (idx' a)) := by
            -- Pull out index 0 of natFinSum!
            have hpull : ∀ {m : Nat} (f : Fin (m + 1) → Nat),
                natFinSum f = f ⟨0, Nat.zero_lt_succ m⟩ + natFinSum (fun i : Fin m => f i.succ) := by
              intro m f
              induction m with
              | zero => simp [natFinSum]
              | succ r ihr =>
                change natFinSum (fun i : Fin (r + 1) => f i.castSucc) + f (Fin.last (r + 1)) =
                       f ⟨0, Nat.zero_lt_succ _⟩ + (natFinSum (fun i : Fin r => f i.succ.castSucc) + f (Fin.last r).succ)
                rw [ihr (fun i : Fin (r + 1) => f i.castSucc), Nat.add_assoc]
                rfl
            rw [hpull]
            rfl
          rw [hsum_eq, Nat.add_mod, hsum', Nat.mod_mod, ← Nat.add_mod]
          -- (x + (target + w - x % w)) % w = target % w!
          have hxlt : x % w < w := Nat.mod_lt x hw
          have h1 : (x + (target + w - x % w)) % w = (x % w + (target + w - x % w)) % w := by
            rw [Nat.add_mod (x % w), Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : x % w + (target + w - x % w) = target + w := by omega
          rw [h2, Nat.add_mod_right]
      | inr hskip =>
        obtain ⟨idx', hinc', hsum'⟩ := ihW target hskip
        let idx : Fin (k' + 1) → Fin (x :: xs).length :=
          fun a => ⟨(idx' a).val + 1, Nat.succ_lt_succ (idx' a).isLt⟩
        refine ⟨idx, fun a b hab => Nat.succ_lt_succ (hinc' a b hab), ?_⟩
        exact hsum'

/-- Soundness of `isStrictSumCover`: connects the executable boolean verifier directly
    to the exact hypothesis `hW` of `crt_amplification`! -/
theorem isStrictSumCover_sound (d h w : Nat) (hw : w ≥ 1) (hd : w ≤ 2 ^ d) (W : List Nat)
    (hcov : isStrictSumCover d h w W = true) :
    ∀ z : Int, ∃ idx : Fin h → Fin W.length,
      (∀ a b : Fin h, a.val < b.val → (idx a).val < (idx b).val) ∧
      (w : Int) ∣ (finSum (fun a => (W.get (idx a) : Int)) - z) := by
  intro z
  let r : Nat := (z % (w : Int)).toNat
  have hr_lt : r < w := by
    have hge : 0 ≤ z % (w : Int) := Int.emod_nonneg z (by omega)
    have hlt : z % (w : Int) < (w : Int) := Int.emod_lt_of_pos z (by omega)
    omega
  have hreach : canReach w h W r = true :=
    allRangeTree_sound (fun r => canReach w h W r) d 0 w (by omega) hcov r (Nat.zero_le r) hr_lt
  obtain ⟨idx, hinc, hsum⟩ := canReach_sound w hw h W r hreach
  refine ⟨idx, hinc, ?_⟩
  -- Convert natFinSum to finSum
  have hcast : finSum (fun a => (W.get (idx a) : Int)) = (natFinSum (fun a => W.get (idx a)) : Int) := by
    clear hinc hsum hreach hcov
    induction h with
    | zero => rfl
    | succ m ih =>
      simp only [finSum, natFinSum, Int.natCast_add]
      rw [ih (fun a => idx a.castSucc)]
  rw [hcast]
  have hr_eq : (r : Int) = z % (w : Int) := by
    have hge : 0 ≤ z % (w : Int) := Int.emod_nonneg z (by omega)
    exact Int.toNat_of_nonneg hge
  have hnat_mod : natFinSum (fun a => W.get (idx a)) % w = r := by
    rw [hsum, Nat.mod_eq_of_lt hr_lt]
  have hdiv_nat := Nat.div_add_mod (natFinSum (fun a => W.get (idx a))) w
  rw [hnat_mod] at hdiv_nat
  have hdiv_z := Int.mul_ediv_add_emod z (w : Int)
  refine ⟨((natFinSum (fun a => W.get (idx a)) / w : Nat) : Int) - z / (w : Int), ?_⟩
  rw [Int.mul_sub]
  have h1 : (w : Int) * ((natFinSum (fun a => W.get (idx a)) / w : Nat) : Int) + (r : Int) =
      (natFinSum (fun a => W.get (idx a)) : Int) := by
    exact_mod_cast hdiv_nat
  omega

-- Certified explicit small-order record seeds (verified directly in Lean 4 kernel!)

def seedH2 : List Nat := [0, 2, 6, 7, 18, 21, 28, 35, 38, 49, 50, 54]
def seedH3 : List Nat := [0, 7, 22, 31, 35, 41, 47, 52, 55]
def seedH4 : List Nat := [0, 8, 12, 45, 46, 47, 52, 67, 82]
def seedH5 : List Nat := [0, 9, 14, 97, 101, 105, 128, 159, 182, 194, 210]

theorem record_seed_h2 : isStrictSumCover 6 2 56 seedH2 = true := by decide
theorem record_seed_h3 : isStrictSumCover 6 3 63 seedH3 = true := by decide
theorem record_seed_h4 : isStrictSumCover 7 4 97 seedH4 = true := by decide
theorem record_seed_h5 : isStrictSumCover 9 5 310 seedH5 = true := by decide

-- Direct bridge corollaries discharging `w >= 1` and `w <= 2^d` to match `hW` of `crt_amplification`
theorem record_seed_h2_cover :
    ∀ z : Int, ∃ idx : Fin 2 → Fin seedH2.length,
      (∀ a b : Fin 2, a.val < b.val → (idx a).val < (idx b).val) ∧
      (56 : Int) ∣ (finSum (fun a => (seedH2.get (idx a) : Int)) - z) :=
  isStrictSumCover_sound 6 2 56 (by decide) (by decide) seedH2 record_seed_h2

theorem record_seed_h3_cover :
    ∀ z : Int, ∃ idx : Fin 3 → Fin seedH3.length,
      (∀ a b : Fin 3, a.val < b.val → (idx a).val < (idx b).val) ∧
      (63 : Int) ∣ (finSum (fun a => (seedH3.get (idx a) : Int)) - z) :=
  isStrictSumCover_sound 6 3 63 (by decide) (by decide) seedH3 record_seed_h3

theorem record_seed_h4_cover :
    ∀ z : Int, ∃ idx : Fin 4 → Fin seedH4.length,
      (∀ a b : Fin 4, a.val < b.val → (idx a).val < (idx b).val) ∧
      (97 : Int) ∣ (finSum (fun a => (seedH4.get (idx a) : Int)) - z) :=
  isStrictSumCover_sound 7 4 97 (by decide) (by decide) seedH4 record_seed_h4

theorem record_seed_h5_cover :
    ∀ z : Int, ∃ idx : Fin 5 → Fin seedH5.length,
      (∀ a b : Fin 5, a.val < b.val → (idx a).val < (idx b).val) ∧
      (310 : Int) ∣ (finSum (fun a => (seedH5.get (idx a) : Int)) - z) :=
  isStrictSumCover_sound 9 5 310 (by decide) (by decide) seedH5 record_seed_h5

-- Exact rational inequalities certifying strict improvement over Bevan-Erskine-Lewis (2017) (Table 2)
theorem beats_BEL_h2 : 56 * 8 > 3 * (seedH2.length ^ 2) := by decide
theorem beats_BEL_h3 : 63 * 125 > 9 * (seedH3.length ^ 3) := by decide
theorem beats_BEL_h4 : 97 * 1296 > 13 * (seedH4.length ^ 4) := by decide
theorem beats_BEL_h5 : 310 * 16807 > 17 * (seedH5.length ^ 5) := by decide

-- Exact rational inequalities certifying strict improvement for the Postage Stamp Problem (Table 3)
theorem beats_postage_h3 : 2 ^ 2 * 56 * 81 > 4 * (3 ^ 3 * seedH2.length ^ 2) := by decide
theorem beats_postage_h4 : 3 ^ 3 * 63 * 1382976 > 7225 * (4 ^ 4 * seedH3.length ^ 3) := by decide
theorem beats_postage_h5 : 4 ^ 4 * 97 * 275625 > 136 * (5 ^ 5 * seedH4.length ^ 4) := by decide
theorem beats_postage_h6 : 5 ^ 5 * 310 * 26244 > 1 * (6 ^ 6 * seedH5.length ^ 5) := by decide

end AsymptoticAdditiveHBases

-- Axiom audit (all main theorems must depend ONLY on standard Lean 4 axioms, zero `sorry`)
#print axioms AsymptoticAdditiveHBases.cyclotomic_unit_diff
#print axioms AsymptoticAdditiveHBases.CRing.vandermonde_invertible
#print axioms AsymptoticAdditiveHBases.cyclotomic_vandermonde_unimodular
#print axioms AsymptoticAdditiveHBases.base_t_carry_reduction
#print axioms AsymptoticAdditiveHBases.crt_amplification
#print axioms AsymptoticAdditiveHBases.nonneg_base_b_transfer
#print axioms AsymptoticAdditiveHBases.trivial_base_r_basis
#print axioms AsymptoticAdditiveHBases.fin_cauchy_schwarz
#print axioms AsymptoticAdditiveHBases.stage1_second_moment_exists
#print axioms AsymptoticAdditiveHBases.stage1_moment_algebra
#print axioms AsymptoticAdditiveHBases.greedy_covering_exists
#print axioms AsymptoticAdditiveHBases.asymptotic_w_lower
#print axioms AsymptoticAdditiveHBases.asymptotic_w_upper
#print axioms AsymptoticAdditiveHBases.isStrictSumCover_sound
#print axioms AsymptoticAdditiveHBases.record_seed_h2
#print axioms AsymptoticAdditiveHBases.record_seed_h3
#print axioms AsymptoticAdditiveHBases.record_seed_h4
#print axioms AsymptoticAdditiveHBases.record_seed_h5
#print axioms AsymptoticAdditiveHBases.record_seed_h2_cover
#print axioms AsymptoticAdditiveHBases.record_seed_h3_cover
#print axioms AsymptoticAdditiveHBases.record_seed_h4_cover
#print axioms AsymptoticAdditiveHBases.record_seed_h5_cover
#print axioms AsymptoticAdditiveHBases.beats_BEL_h2
#print axioms AsymptoticAdditiveHBases.beats_BEL_h3
#print axioms AsymptoticAdditiveHBases.beats_BEL_h4
#print axioms AsymptoticAdditiveHBases.beats_BEL_h5
#print axioms AsymptoticAdditiveHBases.beats_postage_h3
#print axioms AsymptoticAdditiveHBases.beats_postage_h4
#print axioms AsymptoticAdditiveHBases.beats_postage_h5
#print axioms AsymptoticAdditiveHBases.beats_postage_h6

