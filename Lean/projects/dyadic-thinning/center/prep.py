from pathlib import Path
s=Path("rows.cpp").read_text().replace('int d;','int d;ofstream pk("ticks");').replace("if(abs(z)>16&&abs(z)<=32){",'if(abs(z)>16&&w[d]==1)pk<<d<<" "<<q<<" "<<z<<endl; if(abs(z)>16&&abs(z)<=32){')
Path("ticks.cpp").write_text(s)
