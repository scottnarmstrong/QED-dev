"""compare own CT_X coefficients with setEBridgeCtNum/Den (QED/ThreeLoopE/SetEBridgeSumData.lean, coefficient lists low -> high)"""
import sympy
d = sympy.Symbol('d')
lean = {
 'J15': ([-1345024, 5369216, -9260056, 9114988, -5677650, 2337929, -643630, 116673, -13273, 850, -23], [-96, 80, -22, 2]),
 'J16': ([-4375040, 17810144, -31676784, 32658232, -21758460, 9858584, -3104450, 680069, -101611, 9861, -559, 14], [180, -201, 83, -15, 1]),
 'J18': ([467725056, -2471368224, 5944098352, -8656250976, 8553442440, -6085100322, 3224949647, -1298606285, 401292740, -95356717, 17321562, -2368137, 236512, -16333, 699, -14],
         [-43200, 82080, -66348, 29572, -7848, 1240, -108, 4]),
}
mine = {k: sympy.sympify(v, locals={'d': d}) for k, v in eval(open('ct_symbolic.out').read()).items()}
for k, (n, m) in lean.items():
    L = sum(c * d ** i for i, c in enumerate(n)) / sum(c * d ** i for i, c in enumerate(m))
    print(k, 'lean =', sympy.factor(L))
    print('   mine - lean =', sympy.simplify(mine[k] - L), '  ratio =', sympy.factor(sympy.cancel(mine[k] / L)))
