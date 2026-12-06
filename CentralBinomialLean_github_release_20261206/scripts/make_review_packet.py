from pathlib import Path
import re
p=Path('.')
out=['# M1：Gemini向け証明・言明・定義一覧','',
 '主定理の言明、Defs全体、各補題の言明を以下に収録する。残存する` sorry `は明示的な未証明箇所であり、M1全体の完了を意味しない。',
 '', '確認点：主定理がm=0を含む指定級数を表すこと、独自の仮定がないこと、補間係数の選択と零の付値の扱いが論文に忠実であること。',
 '', 'v3とM0は承認済み。ユーザーからGemini査読通過の通知を受領した。主定理の言明とv3は固定したままM1を実装中。','']
for name in ['Main','Defs','BasicAlgebra','Interpolation','CoefficientIdentities','Construction','Minor','Arith','Chebyshev','Height','Nonzero','Remainder']:
 s=(p/'CentralBinomialLean'/f'{name}.lean').read_text()
 out.extend([f'## {name}.lean','','```lean',s.rstrip(),'```',''])
(p/'reports/m1/statements_for_Gemini.md').write_text('\n'.join(out))
